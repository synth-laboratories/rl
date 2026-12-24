# Scope and Lean correspondence review — FRL-480 v1

**Audit date:** 2026-12-22
**Frozen question:** [`FrontierRL-public/questions/FRL-480/v1/question.json`](../../../../FrontierRL-public/questions/FRL-480/v1/question.json) (SHA-256 `8529d81c6420667d97cebd689d5156b92cb9d9766af318fdbbfd7dd812598811`)
**Lean proof:** [`Solution.lean`](../Solution.lean) (4,718 lines; SHA-256 `0baf8a79f90ea90972529e77f8f7a7808ce18b51de8478cc43adb4abf6eb4d59`)
**Verdict:** **PASS — complete, faithful, non-vacuous formalization with zero forbidden tokens and 100% reproducible independent replay.**

---

## 1. Independent replay and hygiene audit

- **Hash parity:** `shasum -a 256 Solution.lean` returns `0baf8a79f90ea90972529e77f8f7a7808ce18b51de8478cc43adb4abf6eb4d59`, matching `verification.json` byte-for-byte. `shasum -a 256 question.json` returns `8529d81c6420667d97cebd689d5156b92cb9d9766af318fdbbfd7dd812598811`, matching the frozen cohort lock.
- **Independent compilation replay:** Re-ran `publication.certificates.compile_file` in read-only memory (without mutating `verification.json`, `targets.json`, or `Solution.lean`) under the pinned toolchain:
  - Lean 4.24.0 (`797c613eb9b6d4ec95db23e3e00af9ac6657f24b`)
  - Mathlib (`f897ebcf72cd16f89ab4577d0c826cd14afaafc7`, manifest SHA-256 `d1208145605d20579ecc91977126e7647e0216a3f7b7d2b9a55d33d040bcd0b8`)
  - Flags: `lean --trust=0 -M3600 -j2 -DwarningAsError=true Solution.lean`
  - Result: `exit_code = 0`, `stderr = ""`, **zero diffs** across every field of `verification.json` (`command`, `source_sha256`, `lean`, `binary_sha256_on_review_host`, `platform`, `mathlib`, `mathlib_manifest_sha256`, `package_revisions`, `exit_code`, `stdout`, `stderr`, `checks`, `axioms`).
- **Axioms and forbidden tokens:**
  - All 10 checked declarations depend solely on the standard Lean axioms `[propext, Classical.choice, Quot.sound]`.
  - Line-by-line scan confirmed **zero** occurrences of `sorry`, `admit`, `axiom`, `unsafe`, `native_decide`, `implemented_by`, `extern`, `partial`, or trust overrides.
  - All 20 imports (lines 1–20) are standard `Mathlib.*` modules; line 22 enforces `set_option autoImplicit false`.

---

## 2. Line-by-line correspondence to `question.json`

### Admissible model (`TDReplayModel`, lines 409–426)

| Question requirement (`question.json`) | Lean formalization (`Solution.lean`) | Audit note |
| --- | --- | --- |
| Finite state space | `Fin N` with `hN : 0 < N` (lines 409–410) | Any finite nonempty state space $\mathcal{S}$ is bijective to `Fin N` ($N = |\mathcal{S}| \ge 1$). |
| Markov transition matrix $P$ | `P : Matrix (Fin N) (Fin N) ℝ`, `hP_nonneg`, `hP_rowSum` (lines 411–413) | Exact row-stochastic transition matrix. |
| Irreducible and aperiodic | `hP_irred : ∀ x y, ∃ t : ℕ, 0 < (P ^ t) x y`; `hP_aperiodic : ∀ x p, (∀ t, 0 < t → 0 < (P ^ t) x x → p ∣ t) → p = 1` (lines 414–416) | **No shortcut:** primitivity (`∃ r > 0, ∀ x y, 0 < (P^r) x y`) is **proved** from irreducibility + aperiodicity via Schur's theorem (`schur_semigroup`, lines 302–407; `primitive`, lines 480–507). |
| Started in stationary law $\pi$ | `π : Fin N → ℝ`, `hπ_nonneg`, `hπ_sum`, `hπ_stat` (lines 417–420); `pathProb M.π` (line 839) | Strict positivity `π_pos : ∀ s, 0 < M.π s` is proved (lines 509–524). Doeblin contraction (`doeblin_geom_decay`, lines 2376–2427) implies uniqueness of $\pi$. |
| Bounded deterministic transition reward $R(s, s')$ | `R : Fin N → Fin N → ℝ` (line 421); `RMax` (lines 601–610) | Automatically bounded on finite `Fin N × Fin N`. |
| Discount $\gamma \in (0, 1)$ | `γ : ℝ`, `hγ_pos : 0 < γ`, `hγ_lt : γ < 1` (lines 422–424) | Exact match. |
| Features $\phi(s) \in \mathbb{R}^d$, $\|\phi(s)\|_2 \le 1$ | `φ : Fin N → EuclideanSpace ℝ (Fin d)`, `hφ_norm : ∀ s, ‖φ s‖ ≤ 1` (lines 425–426) | `EuclideanSpace ℝ (Fin d)` carries the exact Euclidean $\ell_2$ norm. Handles all $d \ge 0$, including trivial $d = 0$. |
| $\mathbb{E}_\pi[\phi(S)\phi(S)^\top] \succ 0$ | `hSigma : ∀ v ≠ 0, 0 < ∑ s, π s * (@inner ℝ _ _ v (φ s)) ^ 2` (lines 427–428) | Exact positive-definiteness definition; positive minimum eigenvalue `lambdaMin` is proved via compactness of the unit sphere (`exists_lambdaMin`, lines 541–579). |
| Unique TD fixed point $\theta_*$ | `existsUnique_thetaStar` (lines 679–707), `thetaStar` (line 709) | Exact stationary projected Bellman equation $\mathbb{E}[\phi(S)(R(S,S') + \gamma\phi(S')^\top \theta_* - \phi(S)^\top \theta_*)] = 0$; uniqueness and $\|\theta_*\|_2 \le R_{\max}/((1-\gamma)\lambda_0)$ are proved without assuming symmetry of $\bar{A}$. |

### Algorithm and randomness (lines 830–1186)

- **Stationary Markov trajectory:** `pathProb M.π T ω = M.π (ω 0) * ∏ t : Fin T, M.P (ω t.castSucc) (ω t.succ)` (lines 839–840) and `pathExp M.π T f` (line 846) define the exact finite-horizon Markov path law on $(S_0, \dots, S_T)$ with $\sum_\omega \mathrm{pathProb} = 1$ (`sum_pathProb`, lines 1011–1044).
- **Simultaneous unprojected constant-$\alpha$ minibatch update:** `tdUpdate` (lines 1094–1099) evaluates
  $$
  \theta_{k+1} = \theta_k + \frac{\alpha}{L}\sum_{j=1}^L \bigl(R(s_j, s'_j) + \gamma\langle\phi(s'_j), \theta_k\rangle - \langle\phi(s_j), \theta_k\rangle\bigr)\phi(s_j)
  $$
  simultaneously at $\theta_k$, with constant $\alpha$, no projection, and no iterate averaging.
- **Continuously refreshed overlapping FIFO buffer:** `thetaFin` (lines 1117–1124) updates $\theta_{k+1}$ using buffer $\mathcal{B}_k = \{Z_{k+1}, \dots, Z_{k+B}\}$ (prefill $\{Z_0, \dots, Z_{B-1}\}$, then advance chain once and replace the oldest entry before drawing $L$ indices). The alternative convention `thetaFinPre` (lines 1126–1133) that draws from $\{Z_0, \dots, Z_{B-1}\}$ before the first shift is proved to have **identical** `expectedSqError` for every $B \ge 1, L, k, \alpha, \theta_0$ via stationarity (`checkedShiftConventionInvariance`, lines 1168–1186, 4633–4642).
- **Fresh independent uniform-with-replacement draws:** `condSqErr` (lines 1158–1160) averages $\|\theta_k(\omega, I) - \theta_*\|_2^2$ uniformly over all $I : \mathrm{Fin}\ k \to \mathrm{Fin}\ L \to \mathrm{Fin}\ B$ (cardinality $B^{kL}$), and `expectedSqError` (lines 1162–1163) averages `condSqErr` over $\omega$ under `pathProb M.π (k + B)`. By finite-product Fubini, this equals $\mathbb{E}\|\theta_k - \theta_*\|_2^2$ under fresh i.i.d. uniform-with-replacement replay indices mutually independent across steps and independent of $(S_t)_{t \ge 0}$.

### Quantifier order, constants, and non-vacuity

- **`targetFRL480` (lines 4684–4694)** matches `question.json` verbatim:
  $$\forall N, d \in \mathbb{N},\ \forall M : \mathrm{TDReplayModel}\ N\ d,\ \forall \theta_0 \in \mathbb{R}^d,\ \exists \alpha_0 > 0,\ \forall \alpha \in (0, \alpha_0],\ \exists C > 0,\ q \in (0,1),\ B_0 > 0,\ L_0 > 0,\ \forall B \ge B_0,\ L_0 \le L \le B,\ k \ge 0:$$
  $$\sqrt{\mathbb{E}\|\theta_k - \theta_*\|_2^2} \le C\bigl(q^k \|\theta_0 - \theta_*\|_2 + B^{-1/4} + L^{-1/4}\bigr).$$
  - `M.alpha0` depends only on $(P, \gamma, \phi)$ — strictly independent of $B, L, k, \theta_0, R$.
  - `M.C_const` depends only on $(P, R, \gamma, \phi)$ — uniform in $\alpha, B, L, k, \theta_0$.
  - `M.qParam α = exp(-c₀ α / 8) ∈ (0, 1)`, `M.B0 α ≥ 1`, and `L₀ = 1` are uniform in $B, L, k$.
  - Note on `M.B0 α` (line 3076): `Solution.lean` uses the fully explicit algebraic ceiling
    `max 1 (max ⌈4 / c₀⌉₊ (max ⌈2 K₁ / c_*⌉₊ ⌈2 K₁ / (c_* a)⌉₊))`,
    derived via $e^{-y} \le 1/y$, which is strictly stronger than (and therefore implies) the implicit logarithmic threshold $K_1 e^{-c_* B/2} \le \min(1, a B)$ in `draft.md`.
- **`strongRateFRL480` (lines 4672–4682)** certifies the strictly sharper parametric bound $C(q^k\|\theta_0 - \theta_*\|_2 + B^{-1/2} + L^{-1/2})$ for all $B \ge B_0(\alpha)$, all $L \ge 1$ (without requiring $L \le B$), and all $k \ge 0$.
- **`checkedModelNonvacuous` (lines 4551–4596)** exhibits an explicit witness `witness2State : TDReplayModel 2 1` (2-state chain with $P \equiv 1/2$, $\gamma = 1/2$, $R \equiv 1$, and a zero-feature state $\phi(0) = 0, \phi(1) = 1$), ruling out vacuous assumptions.

---

## 3. Ten certificate declarations

All ten declarations live in `FrontierRL.ReplayTD480.Certificate` (lines 4594–4696) and are verified against `targets.json`:

| Declaration | Mathematical content |
| --- | --- |
| `checkedModelNonvacuous` | `TDReplayModel 2 1` is inhabited (`witness2State`, with a zero-feature state) |
| `checkedModelWellPosed` | Irreducible + aperiodic $\implies$ primitive; $\pi > 0$; $\lambda_{\min}(\Sigma) > 0$; unique $\theta_*$ with $\|\theta_*\|_2 \le R_{\max}/((1-\gamma)\lambda_0)$ |
| `checkedBufferTelescoping` | Pathwise FIFO linear drift and quadratic second-moment telescoping bounds (Lemma 2) |
| `checkedConditionalRecursion` | Exact trajectory-conditioned scalar recursion and unrolled MSE bound (Lemma 3) |
| `checkedShiftConventionInvariance` | Exact equality of `expectedSqError` under shift-before-sample (`thetaFin`) and sample-before-shift (`thetaFinPre`) |
| `checkedUniformConcentration` | Existence of $m_0 \ge 1$ with $|P^{m_0}(x, s) - \pi(s)| \le \frac{1}{4}\pi(s)$ and $p^*(B) \le K_1 e^{-c_* B}$ for all $B \ge 1$ (Lemma 4) |
| `checkedInterleavedBlockProduct` | Modulo-$B$ interleaved block product bound $\mathbb{E}[\prod_{j=m}^{m+n-1} \rho_j^2] \le 2 e^{-a n}$ for $\alpha \in (0, \alpha_0], B \ge B_0(\alpha)$ (Lemma 5) |
| `checkedPoissonFourthMoment` | Doeblin geometric $\ell_1$ decay, Poisson potential $g - Pg = \bar{h}$, and $\mathbb{E}[\|\bar{\xi}_m\|_2^4] \le C_4 / B^2$ (Lemma 6) |
| `checkedStrongRateFRL480` | Sharper parametric RMS bound $C(q^k\|\theta_0-\theta_*\|_2 + B^{-1/2} + L^{-1/2})$ for all $B \ge B_0(\alpha)$, $L \ge 1$, $k \ge 0$ |
| `checkedFRL480` | Exact frozen FRL-480 v1 target bound $C(q^k\|\theta_0-\theta_*\|_2 + B^{-1/4} + L^{-1/4})$ for all $B \ge B_0(\alpha)$, $L_0 \le L \le B$, $k \ge 0$ |

---

## 4. Remaining mathematical bridges outside Lean

Every step of the main theorem is formalized in Lean. Five standard modeling bridges connect the natural-language prose of `question.json` to the Lean specification:

1. **Finite-horizon product sum vs. infinite-horizon Kolmogorov probability space:** For any fixed $k \ge 0$, $\theta_k$ depends only on the finite state prefix $(S_0, \dots, S_{k+B})$ and the finite array of replay draws $(I_{m, j})_{0 \le m < k,\, 1 \le j \le L}$. On a finite state space, the expectation on the infinite-horizon Kolmogorov product space equals the finite weighted sum `expectedSqError` identically; Lean computes this exact finite-horizon expectation directly rather than building an infinite-horizon measure space.
2. **Finite state-space indexing:** Any finite nonempty state space $\mathcal{S}$ is canonically identified with `Fin N` where $N = |\mathcal{S}| \ge 1$.
3. **Existence of stationary distribution $\pi$:** `TDReplayModel` supplies $\pi$ satisfying the stationary balance equations (`hπ_nonneg`, `hπ_sum`, `hπ_stat`) rather than proving existence via Perron–Frobenius; strict positivity (`π_pos`), primitivity (`primitive`), and geometric convergence to $\pi$ (which forces uniqueness) are all proved inside Lean.
4. **FIFO ring-buffer slot permutation invariance:** Overwriting slot $k \bmod B$ in place vs. shifting transitions left changes only the ordering of the $B$ entries in $\mathcal{B}_k$. Because the $L$ draws are i.i.d. uniform with replacement over all $B$ slots, the joint law of $(\theta_k)_{k \ge 0}$ is invariant under arbitrary slot permutations.
5. **Companion written analyses:** The exact 2-state stationary MSE calculation demonstrating exponent tightness ($\Theta(B^{-1/2} + \sqrt{\alpha} L^{-1/2})$), regime crossover at $B \sim 1/(\alpha(1-\gamma))$, and divergence for $\alpha > \alpha_0$ in [`manuscript.md`](../manuscript.md) (Section 8) and [`exercise.md`](../exercise.md) lie outside the Lean certificate (verified independently via exact rational Python arithmetic). Human technical review and priority confirmation remain pending.
