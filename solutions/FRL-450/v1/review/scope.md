# Formal-to-Informal Correspondence Audit · FRL-450

This review audits `Solution.lean` (`4,954` lines, `254,534` bytes, SHA-256 `d86e20e86ccebc9a39028801f552b48c8e9013dc65d5f5e6edd6a40cb73bc9b0`) line-by-line against the frozen specification in `questions/FRL-450/v1/question.json` (SHA-256 `de9e6c2be09f568053b6fbcae994444b8ac239afb072465120e219b42b6e981d`).

## Independent Replay and Hygiene Verdict

**PASS (exact match, zero warnings, approved axioms only).**

- **Replay command:** Read-only in-memory call to `publication.certificates.compile_file` invoking pinned Lean 4.24.0 (`797c613eb9b6d4ec95db23e3e00af9ac6657f24b`, Mathlib `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`) with flags `--trust=0 -M3600 -j2 -DwarningAsError=true`.
- **Exit status:** `exit_code = 0`, empty `stderr`, zero warnings (~42 s runtime).
- **Receipt parity:** Exact match against saved `verification.json` on `source_sha256`, `lean`, `mathlib`, `checks`, `axioms`, `exit_code`, and `stderr`.
- **Target ordering:** All 5 certified targets in `targets.json` match the 5 `example` / `#print axioms` declarations at lines 4945–4954 of `Solution.lean` in exact order.
- **Axioms:** Strictly `["propext", "Classical.choice", "Quot.sound"]` across all 5 certified targets.
- **Hygiene & asset bounds:**
  - `set_option autoImplicit false` (line 15); only standard Mathlib imports (lines 1–13).
  - Token scan on proof body (pre-suffix, `--` comments stripped): zero occurrences of `sorry`, `admit`, `unsafe`, `axiom`, `axioms`, `partial`, `extern`, `run_cmd`, `macro`, `elab`, `native_decide`, `implemented_by`, `csimp`, `opaque`, or block comments `/-` / `-/`.
  - Asset size `254,534` bytes `< 256,000` bytes (`250 KiB` boundary limit), and `quality.boundary.check_content` passes with zero banned matches.

---

## Line-by-Line Correspondence Against `question.json`

| Frozen clause (`question.json`) | Formal counterpart in `Solution.lean` | Audit verdict |
| --- | --- | --- |
| Three arms with independent streams of i.i.d. $\mathcal{N}(\mu_i, 1)$ observations and unknown $\mu \in \mathbb{R}^3$ | Arms `Fin 3`; `StreamSpace := (Fin 3 × ℕ) → ℝ` (line 1105); `streamLaw μ := Measure.infinitePi (fun p : Fin 3 × ℕ => gaussianReal (μ p.1) 1)` (lines 1107–1108), with `IsProbabilityMeasure (streamLaw μ)`. In Mathlib, `gaussianReal m 1` has mean `m` and variance `1` (`variance_fun_id_gaussianReal` checked at line 433). | **Exact match.** |
| For each known integer horizon $T \ge 3$, observe each arm once in index order; $T$ includes initialization | `initState ω := (fun i => ω (i, 0), fun _ => 1)` (lines 1117–1118); `runBayes T ω` performs `T - 3` adaptive pulls starting from `initState ω`, and `finalState T ω := runBayes T ω (T - 3)` (lines 1125–1130). `finalCounts_sum` (lines 1186–1189) proves `∑ i, (finalCounts T ω i : ℕ) = T` for every `3 ≤ T`. | **Exact match.** Under independent streams, pulling arms `0, 1, 2` once in index order yields state `(fun i => ω (i, 0), fun _ => 1)` at $t = 3$. |
| Independent improper flat priors give proper posterior $\bigotimes_{i=1}^3 \mathcal{N}(\hat\mu_i(t), 1/N_i(t))$ after $t \ge 3$ observations | `Counts := Fin 3 → ℕ+` (line 26), `postVar n := 1 / n` (line 66), `postMeasure m N := Measure.pi (fun i => gaussianReal (m i) (postVar (N i)))` (lines 466–467), and `posteriorPredictive_law` (lines 473–499) proving that under $\theta_a \sim \mathcal{N}(m_a, 1/n)$ and independent noise $\varepsilon \sim \mathcal{N}(0, 1)$, the updated sample mean $(n m_a + \theta_a + \varepsilon)/(n + 1)$ has exact law $\mathcal{N}(m_a, v(n))$ where `vStep n = 1 / (n * (n + 1))` (line 68). | **Exact match.** |
| At each subsequent posterior state choose an arm by exact backward induction over all remaining pulls, minimizing posterior expected terminal loss $\mu^* - \mu_{J_T}$ | `bellmanV 0 m N := ∫ θ, (max3 θ - θ (argmax3 m)) ∂(postMeasure m N)`, `bellmanV (r + 1) m N := min3 (fun a => bellmanQ r a m N)`, `bellmanQ r a m N := ∫ ξ, bellmanV r (nextMean m a (sqrt (vStep (N a)) * ξ)) (incCount N a) ∂(gaussianReal 0 1)` (lines 504–513), and `optimalAction r m N := argmin3 (fun a => bellmanQ r a m N)` (lines 526–527). At step `k ∈ {0, ..., T - 4}` (`3 + k` total pulls, `(T - 4 - k) + 1` pulls remaining), `runBayes` calls `bayesStep (T - 4 - k)` (lines 1120–1128). | **Exact match.** Note indexing shift: `bellmanQ r`, `bellmanWarm r`, `bellmanWTwoArm r`, and `optimalAction r` are indexed by `r : ℕ` equal to pulls remaining *after* the current pull (i.e., `r + 1` pulls remaining before the action). At `T = 4, k = 0` (`1` pull remaining), `T - 4 - 0 = 0` queries `bellmanQ 0` which evaluates `bellmanV 0` after the pull; at `T = 3`, `T - 3 = 0` performs zero adaptive pulls. |
| Recommend an arm $J_T$ of maximal final posterior mean; smallest index among equally optimal sampling actions or recommendations | `argmax3` and `argmin3` (lines 134–143) select the smallest index in `Fin 3`; `argmax3_spec` (lines 248–279) and `argmin3_spec` (lines 284–315) certify both optimality and smallest-index tie-breaking. `recommendedArm T ω := argmax3 (finalMeans T ω)` (lines 1138–1139). Furthermore, `BayesOptimalTraj` (lines 2323–2331) and strict inequalities in `universal_count_cap_Q` and `step_pulls_Z_of_bounds` establish the count cap and main exponential bound independently of tie-breaking. | **Exact match (strictly stronger on tie-breaking).** |
| Frequentist simple regret $R_\mu(T) = \mathbb{E}_\mu[\mu^* - \mu_{J_T}]$ under fixed actual means, each horizon has its own policy | `simpleLoss μ j := max3 μ - μ j` (lines 1141–1142), `simpleRegret μ T := ∫ ω, simpleLoss μ (recommendedArm T ω) ∂(streamLaw μ)` (lines 1144–1145). Non-vacuity of the Bochner integral is explicitly proved via `measurable_optimalAction` (lines 1075–1078), `measurable_runBayes` (lines 1207–1267), `measurable_recommendedArm` (lines 1269–1273), `integrable_simpleLoss_recommendedArm` (lines 1275–1286), and `simpleRegret_nonneg` (lines 1288–1289). | **Exact match.** Zero measurability or Bochner-integrability vacuity. |
| Exponential rate $\liminf_{T \to \infty} -\frac{1}{T}\log R_\mu(T) > 0$ with $-\log 0 = +\infty$, for Lebesgue-a.e. $\mu \in \mathbb{R}^3$ | `expRate μ T : EReal := if simpleRegret μ T ≤ 0 then ⊤ else ((-(Real.log (simpleRegret μ T)) / (T : ℝ) : ℝ) : EReal)` (lines 1147–1148), and `mainAlmostEverywhereConjecture : Prop := ∀ᵐ μ ∂(volume : Measure (Fin 3 → ℝ)), (0 : EReal) < Filter.liminf (fun T : ℕ => expRate μ T) Filter.atTop` (lines 4935–4937). In Mathlib, `(volume : Measure (Fin 3 → ℝ))` is $3$-dimensional Lebesgue measure. Values of `expRate μ T` at `T < 3` do not affect `Filter.liminf` at `Filter.atTop` since `horizonT0 μ ≥ 98304 ≥ 3`. | **Exact match.** |

---

## Certified Targets (`targets.json`, exact order)

| # | Declaration (`FrontierRL.BayesBAI450.Certificate`) | Mathematical content verified |
| --- | --- | --- |
| 1 | `checkedModelAndBellmanEquivalence` (`modelAndBellmanEquivalence`) | Exact posterior predictive mean-update law (`posteriorPredictive_law`), Bellman equivalence $V_r = M - W_r$ and $Q_r^{(a)} = M - W_r^{(a)}$, growth bounds $\max m \le W_r \le M \le \max m + 3$, equivalence `optimalAction = argmax3 bellmanWarm`, and Borel measurability `measurable_optimalAction`. |
| 2 | `checkedUniversalCountCap` (`universalCountCap`) | Strict one-step suboptimality in `bellmanQ` under the square-root count-cap threshold (`universal_count_cap_Q`), universal deterministic cap $3 N_i(T) < 2T$ for arbitrary tie-breaking `BayesOptimalTraj T`, $N_i(T) < \frac{2}{3} T$ for `runBayes`, and second-largest count lower bound $N_{(2)}(T) > \frac{1}{6} T$ for all $T \ge 3$. |
| 3 | `checkedTwoArmReductionAndMargin` (`twoArmReductionAndMargin`) | One-sided Bellman sandwich $0 \le W_r^{(a)} - W_r^{\{X, Z\}, (a)} \le \varepsilon_{Y, X}$ (`two_arm_sandwich_arm`), exponential dominance-error bound (`domErr_le_exp`), exact closed form of `bellmanWTwoArm` via `twoArmH` and `vArmTwo` (`bellmanWTwoArm_closed_form`), and explicit quantitative two-arm margin lower bound (`two_arm_margin_lower_bound`). |
| 4 | `checkedExponentialRegretBound` (`exponentialRegretBound`) | For every pairwise-distinct $\mu \in \mathbb{R}^3$ (`DistinctMeans μ`), explicit finite-horizon regret bound $R_\mu(T) \le 3\Delta_{\max}(\mu) T \exp(-\frac{\Delta_{\min}(\mu)^4}{393216\,\Delta_{\max}(\mu)^2} T)$ for all $T \ge T_0(\mu)$, and explicit asymptotic rate lower bound $\frac{\Delta_{\min}(\mu)^4}{393216\,\Delta_{\max}(\mu)^2} \le \liminf_{T \to \infty} \text{expRate}\,\mu\,T$. |
| 5 | `checkedMainAlmostEverywhereConjecture` (`mainAlmostEverywhereConjecture`) | Full resolution of `FRL-450`: `∀ᵐ μ ∂(volume : Measure (Fin 3 → ℝ)), (0 : EReal) < Filter.liminf (fun T : ℕ => expRate μ T) Filter.atTop`. |

---

## Remaining Bridge and Honest Scope Notes

- **Formal bridge for the frozen question:** **None.** Every model primitive, posterior transition identity, measurability and integrability claim, analytic estimate, and main theorem in `FRL-450/v1/question.json` is proved inside Lean 4 with standard axioms only.
- **Minor technical notes:**
  1. For strict Gaussian spreading of non-affine convex functions (Lemma 2.2 in `manuscript.md`), `Solution.lean` (`convex_gaussian_spread_lt`, lines 1689–1778) uses a symmetric midpoint-excess identity together with `affine_of_convex_midpoint_eq` and `gaussianReal_absolutelyContinuous'`, avoiding right derivatives/subgradients completely while establishing the exact same theorem.
  2. The formal statement proves the stronger quantitative result on the full-measure open dense set `DistinctMeans μ` ($\mathcal{D} \subset \mathbb{R}^3$), establishing that exponential convergence can fail only on the measure-zero union of equal-mean hyperplanes (consistent with Komiyama & Gharat's Theorem 2 on $\{\mu_1 = \mu_2 < \mu_3\}$).
  3. Notice `Solution.lean` certifies the exponential rate for the canonical smallest-index Bayes optimal policy `runBayes` (matching `FRL-450/v1/question.json`), while `BayesOptimalTraj` additionally certifies the deterministic count cap $3 N_i(T) < 2T$ for arbitrary tie-breaking rules, and every optimality inequality in `step_pulls_Z_of_bounds` and `simpleLoss_eq_zero_on_goodEvent` is strict (so arbitrary tie-breaking also satisfies the main exponential regret bound).
  4. Independent human peer review and priority confirmation remain pending.
