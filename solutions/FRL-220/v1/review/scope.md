# Lean correspondence and scope audit — FRL-220 v2

**Review date:** 2026-12-22  
**Verdict:** **PASS — complete correspondence for Theorem 1; 100% independent replay verified.**

The [frozen question](../../../../../../FrontierRL-public/questions/FRL-220/v2/question.json) (SHA-256 `f300902ed192dd5292fbcd25d45e265ae62b0bd623f2c5ecf7c97e3af6f4f95f`) asks for a uniform last-iterate guarantee over every valid public-bound tuple $\mathcal{B}$, accuracy $\varepsilon \in (0, 1)$, and compatible instance and initialization. One admissible $(\mathcal{B}, \varepsilon)$ with a single compatible instance defeating every $(\eta_x, \eta_y, b_x, b_y, K)$ suffices to refute the universal claim.

---

## 1. Line-by-line correspondence audit (`Solution.lean` vs. `question.json`)

Every requirement in `question.json` was verified line-by-line against [Solution.lean](../Solution.lean):

| `question.json` requirement | `Solution.lean` definition / proof | Audit result |
| --- | --- | --- |
| Valid public bounds $N=1, H=1, d=1, \gamma=1/2, \alpha=1, \xi=1 \in (0, 1/N], \zeta=1/4 \in (0, 1/\|A\|], \|S\|=\|O\|=1, \|A\|=2, R_{\max}=L_1=L_2=\Delta_0=1, \varepsilon=1/5 \in (0, 1)$ | Action space `Bool` (`|A|=2`), parameter space `ℝ` (`d=1`), simplex `Delta1` on `Fin 1 → ℝ` with `ξ = 1` ([L37–L45](../Solution.lean#L37-L45)), probability floor `1/4 ≤ pi x a` ([L97–L99](../Solution.lean#L97-L99)), reward bound `\|reward a\| ≤ 1` ([L110–L111](../Solution.lean#L110-L111)), Lipschitz constants `1` ([L216–L241](../Solution.lean#L216-L241)), suboptimality bound `≤ 1` ([L363–L365](../Solution.lean#L363-L365)), threshold `1/5` ([L838–L846](../Solution.lean#L838-L846)). | **Exact match.** Every parameter lies strictly inside the public-bound domain (note $\xi \in (0, 1/N]$ explicitly includes $\xi=1$ when $N=1$). |
| Differentiable policy with valid probabilities $\ge \zeta$ | `pi x a := if a then 1/2 + q x else 1/2 - q x` ([L18–L25](../Solution.lean#L18-L25)); `pi_bounds` proves `1/4 ≤ pi x a ≤ 3/4` ([L97–L99](../Solution.lean#L97-L99)); `pi_sum_one` proves `pi x true + pi x false = 1` ([L106–L109](../Solution.lean#L106-L109)); `hasDerivAt_pi` & `hasDerivAt_pi'` establish genuine differentiability everywhere ([L170–L181](../Solution.lean#L170-L181)). | **Exact match.** No junk `deriv` values; differentiability is proved globally on $\mathbb{R}$. |
| Uniform Euclidean Lipschitz bounds on $\pi_x(a\mid o)$ and $\nabla_x \pi_x(a\mid o)$ | `lipschitz_pi` proves `LipschitzWith 1 (fun x => pi x a)` ([L216–L224](../Solution.lean#L216-L224)); `lipschitz_pi'` and `lipschitz_deriv_pi` prove `LipschitzWith 1 (fun x => pi' x a)` and `LipschitzWith 1 (fun x => deriv (fun z => pi z a) x)` ([L226–L241](../Solution.lean#L226-L241)) via Mathlib's Mean Value Theorem (`lipschitzWith_of_nnnorm_deriv_le`). | **Exact match.** In $d=1$, Euclidean norm is `\|·\|`, so `LipschitzWith 1` on `ℝ` is identical to Euclidean $1$-Lipschitzness. |
| Truncated simplex $\Delta_\xi$, uniform initialization $y_0$, and Euclidean projection $\Pi_{\Delta_\xi}$ | `Delta1 := { y : Fin 1 → ℝ \| (∑ i, y i) = 1 ∧ ∀ i, 1 ≤ y i }` ([L37–L38](../Solution.lean#L37-L38)); `teacherInit := fun _ => 1` ([L40](../Solution.lean#L40)); `teacherInit_mem`, `delta1_unique`, and `teacher_proj_unique` ([L113–L130](../Solution.lean#L113-L130)). | **Exact match.** Certifies that $y_k \equiv (1)$ identically after every projected teacher update regardless of $(\eta_y, b_y)$ and teacher rollouts. |
| Minimax objective $\Phi(x) = \max_{y \in \Delta_\xi}(-\sum_i y_i J_i(x) + \alpha H(y))$ and infimum $\inf \Phi$ | `Phi` defined directly via `sSup` over `Delta1` with $\alpha = 1$ and Shannon entropy `-∑ y i * Real.log (y i)` ([L42–L44](../Solution.lean#L42-L44)); `Phi_eq_neg_J` proves `Phi x = -J x` ([L270–L284](../Solution.lean#L270-L284)); `hasDerivAt_Phi` proves genuine differentiability ([L304–L311](../Solution.lean#L304-L311)); `sInf_range_Phi` proves `sInf (Set.range Phi) = -1/2` genuinely via $\varepsilon$-witnesses ([L324–L361](../Solution.lean#L324-L361)); `Phi_subopt_le_one` proves `Phi x - sInf (Set.range Phi) ≤ 1` ([L363–L365](../Solution.lean#L363-L365)). | **Exact match.** Zero shortcut hardcoding of `Phi` or `sInf`. |
| Score-function estimator $\nabla_x \log \pi_x(a \mid o) \cdot r(a)$ and unbiasedness | `scoreLog x a := deriv (fun z => Real.log (pi z a)) x` and `scoreEst x a := scoreLog x a * reward a` ([L49–L51](../Solution.lean#L49-L51)); `hasDerivAt_log_pi_scoreLog` certifies differentiability via `HasDerivAt.log` ([L375–L378](../Solution.lean#L375-L378)); `scoreEst_true`, `scoreEst_false` derive the exact rational forms ([L380–L408](../Solution.lean#L380-L408)); `scoreEst_unbiased` certifies $\mathbb{E}[\mathrm{scoreEst}(x, A)] = \mathrm{deriv}\,J\,x$ ([L410–L422](../Solution.lean#L410-L422)). | **Exact match.** Defined directly from `deriv (Real.log ∘ pi)` rather than a simplified formula. |
| Algorithm 1 simultaneous ascent update, batch averaging, and on-policy path distribution | `batchScore` averages `scoreEst` over `Fin bx` ($N b_x = b_x$) ([L58–L59](../Solution.lean#L58-L59)); `step ηx x samples := x + ηx * batchScore x samples` ([L61–L62](../Solution.lean#L61-L62)) uses the exact ascent sign (`+ηx`, descending $\Phi = -J$); `iterate` evolves $x_0 \to \dots \to x_K$ ([L64–L72](../Solution.lean#L64-L72)); `pathWeight` computes $\prod_{k<K}\prod_{j<b_x} \pi_{x_k(\omega)}(\omega_{k,j})$ ([L74–L78](../Solution.lean#L74-L78)); `pathWeight_pos` and `pathWeight_sum_one` certify strict positivity and exact total mass $1$ ([L735–L816](../Solution.lean#L735-L816)); `expectedGradNorm` computes $\sum_\omega \mathrm{pathWeight}(\omega)\,|\mathrm{deriv}\,\Phi\,(x_K(\omega))|$ ([L80–L82](../Solution.lean#L80-L82)). | **Exact match.** Indexing `k.castSucc` in `pathWeight` evaluates $\pi$ at $x_k$ before sampling batch $k$, and `Fin.last K` evaluates $|\mathrm{deriv}\,\Phi|$ at the exact terminal iterate $x_K$. |
| Exact quantifier negation and zero vacuity | `frl220_refutation` / `Certificate.disproof` proves `¬ ∃ (ηx ηy : ℝ) (bx by_ K : ℕ), 0 < ηx ∧ 0 < ηy ∧ 0 < bx ∧ 0 < by_ ∧ 0 < K ∧ ∀ init : ℝ, Phi init - sInf (Set.range Phi) ≤ 1 → expectedGradNorm ηx bx K init ≤ 1 / 5` ([L838–L846](../Solution.lean#L838-L846), [L941–L948](../Solution.lean#L941-L948)). Non-vacuity of the witness `x0 ηx K` is explicitly certified in `checkedExpectationLowerBound` ([L929–L939](../Solution.lean#L929-L939)). | **Exact match.** Zero vacuity, zero hidden assumptions, exact quantifier negation. |

---

## 2. Certified declarations (`FrontierRL.Curriculum220.Certificate`)

All 7 terminal declarations in [targets.json](../targets.json) appear in [Solution.lean](../Solution.lean#L852-L966) with verbatim `example : <target> := <name>` and `#print axioms <name>` checks:

| Declaration | Certified Prop | Scope |
| --- | --- | --- |
| `checkedInstance` | `admissible` | Action probability floor $[1/4, 3/4]$, normalization, reward bound $\|r\|\le 1$, and uniqueness / Euclidean projection property of `teacherInit` on $\Delta_1$. |
| `checkedRegularity` | `regularity` | Global `HasDerivAt` for $\pi_x$ and $\pi_x'$, uniform bounds $\|\pi_x'\|\le 1$ and $\|\pi_x''\|\le 1$, and global `LipschitzWith 1` for $\pi_x$, $\pi_x'$, and `deriv (fun z => pi z a)`. |
| `checkedObjectiveAndScore` | `objectiveAndScore` | Equivalence of `Phi` (`sSup` over $\Delta_1$), scalar `sSup`, and $-J(x)$; `HasDerivAt Phi`; `sInf (Set.range Phi) = -1/2`; uniform suboptimality $\le 1$; `HasDerivAt (log ∘ pi)`; exact rational score formulas; exact unbiasedness. |
| `checkedPathwiseEnvelope` | `pathwiseEnvelope` | Pointwise deterministic bracket $\frac{5}{16} < x_K(\omega) \le \frac{1}{2}$ and $|\Phi'(x_K(\omega))| > \frac{1}{5}$ (for both `Phi'` and `deriv Phi`) on every sample path $\omega \in \mathrm{Fin}\,K \to \mathrm{Fin}\,b_x \to \mathrm{Bool}$. |
| `checkedTrajectoryLaw` | `trajectoryLaw` | Exact initial condition, exact Algorithm 1 step recursion, nonnegativity of `pathWeight`, and normalization $\sum_\omega \mathrm{pathWeight}(\omega) = 1$. |
| `checkedExpectationLowerBound` | `expectationLowerBound` | Explicit suboptimality `Phi (x0 ηx K) - sInf (Set.range Phi) ≤ 1` and strict expectation lower bound `1/5 < expectedGradNorm ηx bx K (x0 ηx K)` for all $\eta_x > 0, b_x > 0, K > 0$. |
| `checkedDisproof` | `disproof` | Complete refutation of the existence of any $(\eta_x, \eta_y, b_x, b_y, K) > 0$ satisfying the uniform terminal stationarity bound $\le 1/5$. |

---

## 3. Independent replay, integrity, and hygiene verification

On **2026-12-22**, we independently audited `Solution.lean` and replayed `publication.certificates.compile_file` in read-only memory without modifying `verification.json`:

- **Imports & options:** Standard Mathlib imports only (`GeomSum`, `MeanValue`, `Log.Deriv`, `Fintype.BigOperators`, `FieldSimp`, `Linarith`, `NormNum`, `Positivity`, `Ring`), with `set_option autoImplicit false`.
- **Forbidden token scan:** Zero occurrences of `sorry`, `admit`, `axiom` declarations, `unsafe`, `partial`, `native_decide`, `implemented_by`, `extern`, `sorryAx`, `Lean.ofReduceBool`, or `Lean.trustCompiler`.
- **Byte-for-byte digest match:** `Solution.lean` SHA-256 is `4e70756678031848268e1d0d1cc487b8ea51f4575c5f53465934e22f844b3fe0`, matching `verification.json` identically.
- **Independent replay result:** `compile_file` executed pinned Lean 4.24.0 (`797c613eb9b6d4ec95db23e3e00af9ac6657f24b`) with `--trust=0 -M3600 -j2 -DwarningAsError=true` against Mathlib `f897ebcf72cd16f89ab4577d0c826cd14afaafc7` (manifest SHA-256 `d1208145605d20579ecc91977126e7647e0216a3f7b7d2b9a55d33d040bcd0b8`), returning **exit code `0`**, empty `stderr`, exclusively `[propext, Classical.choice, Quot.sound]` across all 7 declarations, and **exact dictionary equality (`True`)** with the archived `verification.json`.

---

## 4. Remaining prose bridge outside Lean

The remaining conceptual bridges from the Lean certificate to the prose statement in `question.json` are minimal and explicitly accounted for:

1. **POMDP-to-bandit specialization ($N=1, H=1, |S|=|O|=1, |A|=2$):** Lean defines the single-state, single-observation, horizon-1 reward and policy directly on `Bool` rather than instantiating a general multi-level POMDP structure. At $H = 1$ ($t = 0$, $\gamma^0 = 1$ for any $\gamma \in (0, 1)$, e.g. $\gamma = 1/2$), the discounted return and reward-to-go score estimator reduce algebraically to `J` and `scoreEst`.
2. **Teacher update marginalization:** Because `checkedInstance` certifies that `teacherInit = (1)` is the unique point of $\Delta_1$ and uniquely minimizes Euclidean distance to any vector $z \in \mathbb{R}^1$, the teacher iterate stays fixed at $y_k \equiv (1)$ on every path, and the independent teacher rollouts (of size $b_y$ per step) have no effect on $x_k$ and marginalize out with total probability $1$. Lean defines `expectedGradNorm` directly on the student sample space `Fin K → Fin bx → Bool` (size $N b_x = b_x$ per step).
3. **1D Euclidean norm and entropy log base:** In $d = 1$, Euclidean distance and gradient norm coincide with `|·|` on `ℝ`. In `Phi`, `Real.log` uses base $e$; at $N = 1, y_0 = 1$, $\log_b(1) = 0$ for every base $b > 0, b \ne 1$, so $\Phi$ is invariant to the log base.
4. **General parametric family (Theorem 2):** [Theorem 2](../manuscript.md#3-proof-of-theorem-2-general-parametric-refutation) (arbitrary non-degenerate $N, H, d, |A|, \zeta, \xi$ with $|S| \ge 2$ when $H \ge 2$), the continuous-time sharpness calculation, and the Monte Carlo / high-precision numerical checks reside in the written manuscript and Python verification scripts outside the Lean certificate. Theorem 1 alone is logically sufficient to refute the universally quantified claim of FRL-220 v2.
