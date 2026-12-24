# Lean 4 correspondence and independent replay audit — FRL-455 v1

**Audit date:** 2026-12-22  
**Question JSON:** `questions/FRL-455/v1/question.json`  
**Question JSON SHA-256:** `9186ef5c9ae31b4af339df71a414157aa8ea41e3c84fe5e75c69772d978ec82f`  
**Lean source:** `Solution.lean` (3,897 lines; SHA-256 `91097b067999af342a9640e5478b427b253bb32e7793172129b80b540b34513b`)  
**Verdict:** **PASS — Full end-to-end correspondence with zero prose bridge for the frozen statement.**

---

## 1. Independent compilation replay & integrity checks

On 2026-12-22 we independently hashed `question.json` and `Solution.lean`, scanned `Solution.lean` line-by-line (all 3,897 lines) and programmatically for forbidden tokens and untrusted imports, checked all five explicit `example : <target> := <decl>` and `#print axioms <decl>` pairs against `targets.json`, and re-executed `publication.certificates.compile_file` in read-only memory (without overwriting `verification.json`). A second independent read-only `publication.certificates.compile_file` replay on 2026-12-23 (46.40s, `exit_code = 0`, `stderr = ""`) again reproduced `source_sha256` and every field of `verification.json` identically:

- **Byte-for-byte hash match:** `Solution.lean` SHA-256 = `91097b067999af342a9640e5478b427b253bb32e7793172129b80b540b34513b` (matches `verification.json` exactly).
- **Toolchain:** Pinned Lean `797c613eb9b6d4ec95db23e3e00af9ac6657f24b` (4.24.0), Mathlib `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`, `lake-manifest.json` SHA-256 `d1208145605d20579ecc91977126e7647e0216a3f7b7d2b9a55d33d040bcd0b8`.
- **Compiler invocation:** `lean --trust=0 -M3600 -j2 -DwarningAsError=true Solution.lean` — completed in 38s with `exit_code = 0`, `stderr = ""`, zero warnings.
- **Options & imports:** Only `set_option autoImplicit false` and 17 standard Mathlib modules (`Mathlib.Analysis.*`, `Mathlib.Data.*`, `Mathlib.MeasureTheory.*`, `Mathlib.Probability.*`). No custom imports, FFI, or metaprogramming hooks.
- **Forbidden token scan:** Zero occurrences of `sorry`, `admit`, `axiom`, `unsafe`, `partial`, `native_decide`, `implemented_by`, `@[extern`, `dbg_trace`, `Lean.ofReduceBool`, `Lean.trustCompiler`, or block comments `/-`.
- **Axioms:** All five certified terminal declarations depend strictly on `["propext", "Classical.choice", "Quot.sound"]` and match `verification.json` identically.

---

## 2. Line-by-line correspondence with `FRL-455/v1/question.json`

Every hypothesis and conclusion of the frozen statement in `question.json` is compared below against `AdmissibleInstance` (`Solution.lean` lines 750–795), `iterate` (lines 811–814), and `FrontierRL.HarmonicSA455.Certificate.harmonicSALIL` (lines 3864–3877).

| Frozen requirement (`FRL-455/v1/question.json`) | Lean 4 encoding (`Solution.lean`) | Audit finding |
| --- | --- | --- |
| Dimension $\mathbb{R}^d$ and arbitrary vector norm $\|\cdot\|$ | `d : ℕ`, `Vec d := EuclideanSpace ℝ (Fin d)`, `ν : Seminorm ℝ (Vec d)`, `hν : IsVecNorm ν` (`∀ x, ν x = 0 → x = 0`) (L30–L33, L751–L753) | **Exact (slightly broader: covers $d = 0$ as well as all $d \ge 1$).** `Seminorm` imposes only nonnegativity, triangle inequality, and homogeneity; Euclidean equivalence is *proved* from compactness of the unit sphere (`exists_norm_equiv`, L97–L131), never assumed. |
| Measurable state space $(\mathcal{Y}, \mathcal{F})$ and Markov kernel $P$ | `α : Type`, `mα : MeasurableSpace α`, `P : Kernel α α`, `hP_markov : IsMarkovKernel P` (L754–L757) | **Exact (universe `Type 0`).** No topological, Polish, countable, or standard Borel assumption on `α`. |
| Unique invariant probability law $\pi$ | `π : Measure α`, `hπ_prob : IsProbabilityMeasure π` (L758–L759) | **Strictly more general.** `AdmissibleInstance` does not even require uniqueness or explicit $P$-invariance of $\pi$ beyond the everywhere Poisson equation `hPoisson`. Hence every instance of `question.json` is an `AdmissibleInstance`, with zero extra assumptions. |
| Markov chain $(Y_n)$ with kernel $P$ from any initial law | Probability space `(Ω, mΩ, prob)` with `IsProbabilityMeasure prob`, `Y : ℕ → Ω → α`, `hY_meas : ∀ n, Measurable (Y n)`, and `hMarkov : ∀ n B, MeasurableSet B → prob[(B.indicator 1) ∘ Y (n + 1) | natFiltration Y hY_meas n] =ᵐ[prob] fun ω => (P (Y n ω) B).toReal` (L760–L768) | **Exact.** `natFiltration Y hY_meas n = ⨆ k ≤ n, comap (Y k) mα` is $\sigma(Y_0, \dots, Y_n)$. No restriction on the initial law of $Y_0$, and no mixing or ergodicity rate is assumed. |
| Deterministic $\theta_0 \in \mathbb{R}^d$ and harmonic update $\theta_{n+1} = \theta_n + \frac{a}{n+1} F(\theta_n, Y_n)$ | `θ₀ : Vec d`, `stepSize a n := a / ((n : ℝ) + 1)`, `iterate I 0 _ = I.θ₀`, `iterate I (n + 1) ω = I.iterate n ω + stepSize I.a n • I.F (I.iterate n ω) (I.Y n ω)` (L717, L779, L811–L814) | **Exact.** Indexing starts at $n = 0$ with $\alpha_0 = a/1$, $\alpha_n = a/(n+1)$, matching the frozen recursion verbatim. |
| Joint measurability, uniform Lipschitzness, and uniform boundedness at $\theta_*$ of $F$ and $H$ in $\|\cdot\|$ | `hF_meas : Measurable (Function.uncurry F)`, `hH_meas : Measurable (Function.uncurry H)`, `hF_lip`, `hF_bdd`, `hH_lip`, `hH_bdd` with nonnegative constants `L_F, B_F, L_H, B_H` (L769–L772, L785–L792) | **Exact.** Because `IsProbabilityMeasure π` forces `α` to be nonempty, `B_F, B_H ≥ 0` are automatic from `hF_bdd`/`hH_bdd`; `L_F, L_H ≥ 0` are standard nonnegativity of Lipschitz constants (automatic for $d \ge 1$, lossless for $d = 0$). |
| Mean field $f(\theta) = \int F(\theta, y)\,\pi(dy)$, $\kappa$-contractive $T = I + f$ ($\kappa \in (0, 1)$, possibly nonlinear/nonsmooth) with fixed point $\theta_*$ | `hκ_pos : 0 < κ`, `hκ_lt : κ < 1`, `hT_contr : ∀ θ θ', ν ((θ + ∫ y, F θ y ∂π) - (θ' + ∫ y, F θ' y ∂π)) ≤ κ * ν (θ - θ')`, `hT_fix : θ_star + ∫ y, F θ_star y ∂π = θ_star` (L781–L782, L793–L794) | **Exact.** Neither linearity nor differentiability of $T$ is assumed. Bochner integrability of $y \mapsto F(\theta, y)$ under $\pi$ and $y' \mapsto H(\theta, y')$ under $P(y, \cdot)$ follows automatically from joint measurability + uniform linear growth + finite-dimensional norm equivalence (verified explicitly in `hH₀_integrable`, L946–L954), so Bochner integrals never hit Mathlib's non-integrable junk value `0`. |
| Everywhere Poisson equation $H_\theta(y) - (PH_\theta)(y) = F(\theta, y) - f(\theta)$ | `hPoisson : ∀ θ y, H θ y - ∫ y', H θ y' ∂(P y) = F θ y - ∫ y', F θ y' ∂π` (L795) | **Exact.** |
| Strict gain margin $a > 0$, $2a(1-\kappa) > 1$ | `ha_pos : 0 < a`, `hmargin : 1 < 2 * a * (1 - κ)` (L783–L784) | **Exact.** |
| Conclusion: $\limsup_{n\to\infty} \frac{n\|\theta_n - \theta_*\|^2}{\log\log n} < \infty$ a.s. | `harmonicSALIL` (L3864–L3877) proves all three forms simultaneously for every `I : AdmissibleInstance`: (1) `∃ C > 0`, `∀ᵐ ω`, `Filter.limsup (fun n => (((n * ν(θ_n ω - θ_*)^2) / log (log n) : ℝ) : EReal)) atTop ≤ (C : EReal)`; (2) `∀ᵐ ω`, `Filter.limsup ... atTop < ⊤`; (3) `∃ C > 0`, `∀ᵐ ω`, `∀ᶠ n in atTop`, `n * ν(θ_n ω - θ_*)^2 ≤ C * log (log n)`. | **Exact and stronger.** Using `EReal` (a `CompleteLattice`) guarantees `Filter.limsup` never returns Mathlib's `ℝ`-valued unbounded junk value `0`: `< ⊤` holds if and only if the sequence is eventually bounded above. Conjunct (3) additionally certifies the explicit eventually-bounded inequality without even invoking `Filter.limsup`, and conjuncts (1) and (3) establish a **deterministic** finite constant $C$ (stronger than the trajectory-dependent constant allowed by `question.json`). |

---

## 3. Audit of the five certified terminal declarations

All terminal targets live in `namespace FrontierRL.HarmonicSA455.Certificate` (lines 3797–3897):

| Certified declaration | Target `Prop` | Mathematical content verified |
| --- | --- | --- |
| `checkedMoreau` | `moreauProperties` | Finite-dimensional norm equivalence, unique Moreau proximal minimizer, $C^{1,1}$ upper/lower quadratic bounds, $(1/\mu)$-Lipschitz gradient, $2$-homogeneity, Euler identity $\langle \nabla M(z), z \rangle = 2 M(z)$, norm equivalence $\frac{1}{2(1+u^2\mu)}\nu(z)^2 \le M(z) \le \frac{1}{2}\nu(z)^2$, dual Cauchy–Schwarz bound $|\langle \nabla M(z), w \rangle| \le \sqrt{2 M(z)}\,\nu(w)$, and contraction drift $\langle \nabla M(z), T_0 z - z \rangle \le -2(1-\kappa\sqrt{1+u^2\mu}) M(z)$ for any nonlinear nonsmooth $T_0$. |
| `checkedPoissonDrift` | `poissonDrift` | Exact perturbed-iterate identity $z_{n+1} = z_n + \Delta_n$, Bochner inequality in arbitrary norm via Hahn–Banach, functional monotone class proof of $\mathbb{E}[\xi_{n+1} \mid \mathcal{G}_n] = 0$ a.s. (lines 1027–1360 and `xiStep_condExp_zero` at L1589), and global one-step Moreau–Lyapunov recursion plus localized bound $|\xi_{n+1}| \le \frac{B}{n+1}\sqrt{V_n}$ on $\{V_n \le 1\}$ for all $n \ge N_1$. |
| `checkedAlmostSureConvergence` | `almostSureConvergence` | Shifted nonnegative supermartingale $W_k = V_{k+N_1} + K \sum_{j \ge k+N_1} (j+1)^{-2}$ and almost-sure convergence $V_n \to 0$ a.s. via Mathlib's `Submartingale.exists_ae_tendsto_of_bdd`, telescoping expectations, Tonelli (`lintegral_tsum`), and divergence of the harmonic series. |
| `checkedUniformExpMoments` | `uniformExpMoments` | Zero-absorbing localization at $\tau_m = \inf\{n \ge m : V_n > 1\}$ (`truncV`, `truncXiStep` with predictable index `n < exitTime m ω`), elementary symmetric conditional Hoeffding lemma ($\cosh x \le e^{x^2/2}$), conditional MGF contraction, concave Jensen via weighted AM–GM (`rpow_integral_le`), and uniform exponential moment bound $\sup_{n \ge m} \mathbb{E}[\exp(\gamma n \widetilde{V}_n)] \le \exp(M_m)$. |
| `checkedHarmonicSALIL` | `harmonicSALIL` | Finite-horizon Ville maximal inequality by disjoint first-hitting induction (`finite_supermartingale_ville`), dyadic harmonic sum $< 1$, $O(k^{-2})$ block tail probabilities, first Borel–Cantelli lemma, countable delocalization over $m \ge m_0$, removal of the $O(1/n)$ Poisson shift, and all three forms of the terminal LIL theorem. |

---

## 4. Non-vacuity, sign/indexing audit, and remaining scope boundaries

- **Non-vacuity:** `AdmissibleInstance` is visibly inhabited by rich nontrivial models (e.g. $d = 1$ with $|\cdot|$, 2-state Markov chain $Y_n \in \{\pm 1\}$ with transition matrix $\bigl(\begin{smallmatrix} p & 1-p \\ 1-p & p \end{smallmatrix}\bigr)$, $F(\theta, y) = -(1-\kappa)\theta + y$, $H_\theta(y) = \frac{y}{2(1-p)}$, $a > \frac{1}{2(1-\kappa)}$; as well as multi-dimensional $\ell_\infty$-contractive tabular Q-learning on finite ergodic MDPs).
- **Resolution of referee hygiene checks:** Verified in `Solution.lean` that Step 1's finite-horizon bound is named `U` (line 973) while Lemma 2's increment constants are named `E₀, E₁` (lines 1781–1782), eliminating the $D_0, D_1$ reuse in `draft.md`; and `truncXiStep m n ω := if (n : ℕ∞) < I.exitTime m ω then I.xiStep n ω else 0` (lines 2744–2745) pairs the $\mathcal{G}_n$-measurable event $\{n < \tau_m\}$ directly with the step-$(n \to n+1)$ increment `xiStep n`, matching the mathematical proof's $\widetilde{\xi}_{n+1} = \xi_{n+1}\mathbf{1}_{\{\tau_m > n\}}$ with zero off-by-one error.
- **What remains outside Lean:**
  1. **Zero prose bridge for the main frozen question:** Every analytic, convex-analytic, measure-theoretic, and probabilistic step establishing FRL-455 v1 is formalized end-to-end inside `Solution.lean`.
  2. **Type-universe restriction (`Type 0`):** `α Ω : Type` live in Lean universe `0`, which includes all standard measurable and probability spaces (`ℕ`, `ℝ`, `Fin k`, Euclidean spaces, canonical sequence path spaces `ℕ → α`, etc.) but is not universe-polymorphic (`Type u`).
  3. **Outside the certificate (prose-only supplementary remarks):** The sharper constant remark $C_* = 2q^2/\gamma$ (vs. the certified $C_* = 8q^2/\gamma$), the exact 1D symmetric 2-state Markov-chain LIL calibration $\frac{2a^2 p}{(1-p)(2a(1-\kappa)-1)}$ (reducing to $\frac{2a^2}{2a(1-\kappa)-1}$ for i.i.d. Rademacher noise $p = 1/2$), and the critical/subcritical phase-transition analysis ($2a(1-\kappa) \le 1$) in `manuscript.md` and `exercise.md` are written exposition outside the Lean certificate.
