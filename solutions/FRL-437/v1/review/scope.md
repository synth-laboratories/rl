# Formal Verification Scope & Correspondence Audit — FRL-437 v1

- **Frozen question:** [FrontierRL-public/questions/FRL-437/v1/question.json](../../../../questions/FRL-437/v1/question.json) (`SHA-256: 951deca211bb35b01a230f04801e4c0ea6203f4f0c825b79a9411f326febe63e`)
- **Lean source:** [Solution.lean](../lean/Solution.lean) (8,803 lines, 482,810 bytes, `SHA-256: 1f2fab683ef1919175e7ae8ccfb9747ac742f951cc779b18ea583b65d32438a3`)
- **Targets manifest:** [targets.json](file://`targets.json`) (`SHA-256: 288aa469fa844407d049128965ee85aa3d5a6487eb0eb14706a9d2b72f73aa31`)
- **Verification receipt:** [verification.json](file://`verification.json`) (`SHA-256: ebbbe354ca3433729010ea285f952c53f31e13a8da3e5fcede569c05be39c2a1`)
- **Audit date:** 2026-12-23
- **Audit verdict:** **PASS — Exact faithful correspondence with zero vacuity, zero hidden assumptions, zero forbidden tokens, and 100% independent replay match.**

---

## 1. Independent Replay and Trust Audit

On 2026-12-23, `Solution.lean` was re-verified independently in read-only memory (without mutating `verification.json`, `targets.json`, or `Solution.lean`) via `publication.certificates.compile_file` using the pinned toolchain:

- **Lean revision:** `797c613eb9b6d4ec95db23e3e00af9ac6657f24b` (Lean 4.24.0)
- **Mathlib revision:** `f897ebcf72cd16f89ab4577d0c826cd14afaafc7` (`mathlib_manifest_sha256: d1208145605d20579ecc91977126e7647e0216a3f7b7d2b9a55d33d040bcd0b8`)
- **Flags:** `lean --trust=0 -M3600 -j2 -DwarningAsError=true Solution.lean`
- **Result:** Exit code `0`, empty `stderr`, wall-clock time `1m25s`.
- **Byte-for-byte hash match:** Computed `source_sha256` = `1f2fab683ef1919175e7ae8ccfb9747ac742f951cc779b18ea583b65d32438a3`, identical to `verification.json`. All five target checks, `stdout`, and axiom lists matched `verification.json` identically.
- **Forbidden-token scan:** Zero occurrences of `sorry`, `admit`, `axiom`, `opaque`, `unsafe`, `partial`, `native_decide`, `implemented_by`, or `@[extern]`. Exactly one option (`set_option autoImplicit false`, L20). All 18 imports (L1–L18) are standard Mathlib analysis/algebra/tactic modules.
- **Axiom check:** Every terminal certificate prints exclusively `[propext, Classical.choice, Quot.sound]`.

---

## 2. Line-by-Line Model Correspondence Against `question.json`

Every component of the frozen setup in `question.json` was audited against Section 1–9 of [Solution.lean](../lean/Solution.lean):

| Frozen specification (`question.json`) | Lean definition (`Solution.lean`) | Correspondence audit |
| --- | --- | --- |
| Finite state and action sets $X, A$ | `TabularInstance (nX nA : ℕ)` with `hnX : 0 < nX`, `hnA : 0 < nA`; states `Fin nX`, actions `Fin nA`, rows `Row nX nA := Fin nX × Fin nA` (L30, L39–L41) | Exact up to canonical finite bijection $X \simeq \mathrm{Fin}\,|X|$, $A \simeq \mathrm{Fin}\,|A|$. Nonemptiness is forced by the existence of probability laws $P(\cdot \mid x, a)$ and $\pi(\cdot \mid x)$. |
| Transition law $P$, Markov policy $\pi$, discount $\gamma \in (0, 1)$ | `P : Row nX nA → Fin nX → ℝ`, `hP_nonneg`, `hP_sum`; `π : Fin nX → Fin nA → ℝ`, `hπ_nonneg`, `hπ_sum`; `γ : ℝ`, `hγ_pos : 0 < γ`, `hγ_lt : γ < 1` (L42–L50) | **Exact.** Zero extra regularity assumptions: no irreducibility, aperiodicity, ergodicity, or strict positivity imposed. Transient states and zero entries are freely permitted. |
| Deterministic finite initial logits $\phi_0(x, a)$ | `φ₀ : Logits nX nA` (`Row nX nA → Fin nX → ℝ`) (L31, L51) | **Exact.** Completely arbitrary finite real logits; no zero-centering or norm restriction assumed. |
| Power-law steps $\alpha_k = c(k+1)^{-b}$, $c > 0$, $b \in (1/2, 1)$ | `hc_pos : 0 < c`, `hb_gt : (1/2 : ℝ) < b`, `hb_lt : b < 1`, `stepSize M k := M.c * ((k + 1 : ℝ) ^ (-M.b))` (L52–L57, L63–L64) | **Exact.** At $k = 0$, $\alpha_0 = c \cdot 1^{-b} = c$; covers the authors' $c = 0.75, b = 0.6$ as well as the critical exponent $b = 2/3$ and all $b \in (1/2, 1)$. |
| Target $\mu_\gamma^\pi(y \mid x, a)$ = law of $X_T$ from $(x, a)$ under $\pi$ for $T \sim \mathrm{Geom}(1-\gamma)$ on $\{1, 2, \dots\}$ | `Q M r r' := M.P r r'.1 * M.π r'.1 r'.2` (L60); `Pstep M 0 := M.P`, `Pstep M (t+1) r y := ∑ r', Q M r r' * Pstep M t r' y` (L75–L77); `geomMass M t := (1 - M.γ) * M.γ ^ t` (L79); `muStar M r y := ∑' t, geomMass M t * Pstep M t r y` (L82) | **Exact.** With $t = T - 1 \in \mathbb{N}$, `Pstep M t (x, a) y` equals $\mathbb{P}(X_{t+1} = y \mid X_0 = x, A_0 = a)$ and `geomMass M t` equals $\mathbb{P}(T = t+1) = (1-\gamma)\gamma^t$. Also proved in `muStar_bellman` / `bellmanOp_unique` (L1810–L1875) to be the unique fixed point of `bellmanOp M`. |
| Synchronous rowwise softmax $\mu_k = \mathrm{softmax}(\phi_k)$ | `softmax v y := Real.exp (v y) / ∑ z, Real.exp (v z)`, `softmaxRowwise φ r := softmax (φ r)` (L69–L73) | **Exact.** |
| Fresh independent row draws $X' \sim P(\cdot \mid x,a)$, $A' \sim \pi(\cdot \mid X')$, $Y \sim \mu_k(\cdot \mid X', A')$ conditional on past | `rowOutcomeProb M φ r o := Q M r o.1 * softmax (φ o.1) o.2` (L88–L90); `stepProb M φ ω := ∏ r, rowOutcomeProb M φ r (ω r)` (L92–L94); `Path nX nA k`, `pathProb M` (L102–L121) | **Exact finite-horizon Markov transition kernel.** Draws $Y$ from the *current* $\mu_k$ (not $\mu_{k+1}$), independently across all rows $r \in \mathcal{R}$ conditional on the past history. |
| Logit recursion $\phi_{k+1}(x,a) = \phi_k(x,a) + \alpha_k[(1-\gamma)e_{X'} + \gamma e_Y - \mu_k(\cdot \mid x, a)]$ | `stepUpdate M j φ ω r y := φ r y + stepSize M j * ((1 - M.γ) * indicator (ω r).1.1 y + M.γ * indicator (ω r).2 y - softmax (φ r) y)` (L96–L100); `phiAt M 0 () := M.φ₀`, `phiAt M (k+1) (h, ω) := stepUpdate M k (phiAt M h) ω` (L112–L114) | **Exact.** Verified index alignment: `(ω r).1.1` is $X'$, `(ω r).2` is $Y$, `indicator z y` is $e_z(y)$, and step $k \to k+1$ uses `stepSize M k` $= \alpha_k$. |
| Objective $R_k = \mathbb{E}[\sum_{x,a}\|\mu_k(\cdot \mid x,a) - \mu_\gamma^\pi(\cdot \mid x,a)\|_2^2]$ and zero-entry error $R_k^{(Z)}$ | `totalErr M k := expAt M k (fun p => ∑ r, rowL2Sq (muAt M p r) (muStar M r))` (L150–L151); `rowZeroErr` (L153–L154); `zeroErr` (L156–L158) | **Exact.** |
| Predicates $(\mathrm{Z})$ and $(\mathrm{V})$ | `HasZeroTarget M := ∃ r z, muStar M r z = 0` (L160–L161); `backupVar M μ r v` = $v^\top \Sigma_r(\mu) v$ (L163–L167); `HasBackupVariance M := ∃ r v, backupVar M (muStar M) r v ≠ 0` (L169–L170) | **Exact.** Since $\Sigma_r^*$ is symmetric positive semidefinite, $\Sigma_r^* \ne 0 \iff \exists v, v^\top \Sigma_r^* v \ne 0$. Classical dichotomy over `(Z)` and `(V)` partitions all instances into four exhaustive, mutually exclusive regimes. |
| Fixed-instance sharp asymptotic order $\Theta(\cdot)$ | `IsBigO f g := ∃ C > 0, ∃ K, ∀ k ≥ K, f k ≤ C * g k`; `IsBigOmega f g := ∃ c > 0, ∃ K, ∀ k ≥ K, c * g k ≤ f k`; `IsTheta f g := IsBigOmega f g ∧ IsBigO f g` (L172–L179) | **Exact.** For nonnegative `f` and positive `g k = k^(-p)` ($k \ge 1$), `IsTheta f g` is strictly equivalent to $0 < \liminf f_k / g_k \le \limsup f_k / g_k < \infty$, with constants depending only on the fixed instance `M`. Quantifiers are quantified *inside* `∀ M`, matching the fixed-instance convention of `question.json`. |

---

## 3. Five Terminal Certificates (`FrontierRL.SuccessorCE437.Certificate`)

All five certificates live at [Solution.lean L8716–L8803](../lean/Solution.lean#L8716-L8803) and are verified by explicit `example : <target> := <decl>` and `#print axioms <decl>` lines:

| Certificate | Mathematical content verified in Lean |
| --- | --- |
| `checkedStructuralClassification` | `muStar M` is the unique fixed point of `bellmanOp M`; `HasZeroTarget M ↔ ∃ r z, ∀ t, Pstep M t r z = 0`; support monotonicity `0 < Q M r r' → suppSet M r' ⊆ suppSet M r`; `¬ HasBackupVariance M ↔ ∀ r, DetOneStepToAbsorbing M r`; `(¬ HasZeroTarget M ∧ ¬ HasBackupVariance M) ↔ nX = 1`; $\gamma$-independence of both `HasZeroTarget` and `HasBackupVariance`. |
| `checkedHighProbLocalization` | For every `M` and `δ > 0`, there exist `k₀ ≥ 16`, `c₁ > 0`, `c₂ > 0` such that `probAt M k (BadLocEvent M δ k) ≤ exp(-c₁ (log k)²) + 2 exp(-c₂ k^(2b - 1))` for all `k ≥ k₀`, where `BadLocEvent M δ k` is $\{\exists j \in [\lfloor k/4 \rfloor, k], \exists r, \|\mu_j(\cdot \mid r) - \mu_r^*\|_1 > \delta\}$, and `IsSuperPolySmall` ($o(k^{-p})$ for every $p \in \mathbb{R}$). |
| `checkedZeroEntryExactRate` | For every row `r` with `(zeroSet M r).Nonempty`: universal non-asymptotic lower bound `∃ c_lb > 0, ∀ k, c_lb / (1 + Gamma M k)^2 ≤ rowZeroErr M r k`, and sharp rate `rowZeroErr M r = Θ(k^(-2(1-b)))`. Whenever `HasZeroTarget M`, `zeroErr M = Θ(k^(-2(1-b)))`. |
| `checkedInteriorAndVarianceBounds` | Universal upper bound `totalErr M = O(upperRate M)` with `upperRate M k = k^(-2(1-b)) 1_{(Z)} + k^(-b) 1_{(V)}`; backup-variance lower bound `HasBackupVariance M → (¬ HasZeroTarget M ∨ M.b ≤ 2/3) → totalErr M = Ω(k^(-b))`. |
| `checkedSharpFourRegimeRates` | Complete four-regime classification of `totalErr M`: Regime 1 (`¬(Z) ∧ ¬(V)`) $\implies \forall k, R_k = 0$; Regime 2 (`¬(Z) ∧ (V)`) $\implies R_k = \Theta(k^{-b})$; Regime 3 (`(Z) ∧ ¬(V)`) $\implies R_k = \Theta(k^{-2(1-b)})$; Regime 4 (`(Z) ∧ (V)`) $\implies R_k = \Theta(k^{-\min(b, 2(1-b))})$ plus explicit piecewise rates for $b < 2/3$, $b = 2/3$, and $b > 2/3$; plus zero-entry refinement (`zeroErr M` and every nonempty `rowZeroErr M r` are $\Theta(k^{-2(1-b)})$ whenever `(Z)` holds). |

---

## 4. Explicit Remaining Modeling Bridge Outside Lean

The formal proof is mathematically complete for the frozen theorem, leaving only three standard, explicitly delimited bridges outside the Lean kernel:

1. **Finite-set relabeling:** Any finite nonempty state and action sets $X, A$ are identified with `Fin |X|` and `Fin |A|`. All quantities in FRL-437 are invariant under relabeling of $X$ and $A$.
2. **Finite-horizon vs. infinite-horizon probability space:** Lean formalizes the exact finite-horizon trajectory space `(Path nX nA k, pathProb M)` and its finite-sum expectations `expAt M k` and probabilities `probAt M k`, rather than constructing a single ambient Kolmogorov product measure on infinite trajectories $(\Omega, (\mathcal{F}_k)_{k \ge 0}, \mathbb{P})$. By the Ionescu-Tulcea / Kolmogorov marginal consistency theorem, for every fixed $k \in \mathbb{N}$ the marginal law of $(\phi_0, \dots, \phi_k)$ on any probability space carrying the recursion is identically `pathProb M`, so `totalErr M k`, `zeroErr M k`, `rowZeroErr M r k`, and `probAt M k (BadLocEvent M δ k)` agree identically with expectations on the infinite-horizon process.
3. **Heuristic leading-constant remark and numerical experiments:** The ODE/linearized leading-constant decomposition $R_k \approx \|B\|_F^2 / \Gamma_k^2 + \alpha_k \operatorname{tr}(V)$ (with $B = (I - \gamma Q)^{-1} D$ and Lyapunov covariance $V$) in [manuscript.md](../manuscript.md) and the worked finite-horizon crossover calculations in [exercise.md](../exercise.md) lie strictly outside the Lean certificate and are explicitly marked as heuristic / non-certified. Only the sharp $\Theta(\cdot)$ orders and non-asymptotic bounds listed in Section 3 are formally verified.

Human editorial review and independent priority review remain outstanding.
