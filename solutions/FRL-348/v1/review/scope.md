# Formal-to-Informal Correspondence Audit · FRL-348

This review audits `Solution.lean` (`4,433` lines, `252,958` bytes, SHA-256 `63115342537c131556ce652f4d277b5feb02e396ee13e4cc5092d1b1d19f4547`) line-by-line against the frozen specification in `questions/FRL-348/v1/question.json` (SHA-256 `b823ce8cd51ebc8b00ef504d285a42fcf90d70eda359259626e1d9cad2ec866f`).

## Independent Replay and Hygiene Verdict

**PASS (exact match, zero diff).**

- **Replay command:** Read-only in-memory call to `publication.certificates.compile_file` invoking pinned Lean 4.24.0 (`797c613eb9b6d4ec95db23e3e00af9ac6657f24b`, Mathlib `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`) with flags `--trust=0 -M3600 -j2 -DwarningAsError=true`.
- **Exit status:** `exit_code = 0`, empty `stderr`, zero warnings.
- **Receipt parity:** Exact diff `{}` against saved `verification.json` on all fields (`source_sha256`, `binary_sha256_on_review_host`, `mathlib_manifest_sha256`, `package_revisions`, `checks`, `axioms`, `stdout`, `stderr`, `exit_code`).
- **Target ordering:** All 7 certified targets in `targets.json` match the 7 `example` / `#print axioms` declarations at lines 4420–4433 of `Solution.lean` in exact order.
- **Axioms:** Strictly `["propext", "Classical.choice", "Quot.sound"]` across all 7 certified targets.
- **Hygiene & asset bounds:**
  - `set_option autoImplicit false` (line 16); only standard Mathlib imports (lines 1–14).
  - Token scan on proof body (pre-suffix, comments stripped): zero occurrences of `sorry`, `admit`, `unsafe`, `axiom`, `axioms`, `partial`, `extern`, `run_cmd`, `macro`, `elab`, `native_decide`, `implemented_by`, `csimp`, stray `#`, or block comments `/-` / `-/`.
  - Asset size `252,958` bytes `< 256,000` bytes (`250 KiB` limit), and `quality.boundary.check_content` passes with zero banned matches.

---

## Line-by-Line Correspondence Against `question.json`

| Frozen clause (`question.json`) | Formal counterpart in `Solution.lean` | Audit verdict |
| --- | --- | --- |
| Fix $K \ge 2$ | Universal hypothesis `{K : ℕ} (hK : 2 ≤ K)` across `consistentUpperBound`, `sequentialCertificationFamily`, `exactPointwiseSupremum`, `hypercubeBayesLowerBound`, `hypercubeMinimaxCeiling`, and `mainDisproof` (lines 4373–4414). | **Exact match.** |
| $K$ independent Gaussian reward streams of unit variance and unknown means $\mu \in (\mathbb{R}\setminus\{0\})^K$; threshold zero | `Admissible μ := ∀ i : Fin K, μ i ≠ 0` (lines 36–37); `trueSign μ := fun i => decide (0 < μ i)` with `SignVec K := Fin K → Bool` and `signVal b := if b then 1 else -1` (lines 25–34). `streamProdMeasure μ := Measure.pi (fun i => Measure.pi (fun _ : Fin T => gaussianReal (μ i) 1))` (lines 1165–1166), where `gaussianReal θ 1` has variance $1$ (`gaussianReal_integral_sub_mean_sq`, line 699). Exact equivalence between the $K$-stream product law (`streamMeasure A.ν₀ μ` pushed forward by `runStreams A`) and the sequential Gaussian law (`A.law μ`) is formally proved in `runStreams_map_eq_policyLaw` and `streamErrorProb_eq_errorProb` (lines 1759–1831) and certified in Target 1. | **Exact match.** |
| For every integer budget $T \ge K$, a policy $A_T$ adaptively takes exactly $T$ observations and returns the $K$ signs; learner randomness included | `Policy.{u} K T` (lines 1091–1099) carries an arbitrary universe-polymorphic measurable probability space `(Ω₀ : Type u, [MeasurableSpace Ω₀], ν₀, [IsProbabilityMeasure ν₀])`, measurable predictable arm selectors `arm : ∀ t : Fin T, Ω₀ × (Fin t.1 → ℝ) → Fin K`, and a measurable terminal sign recommender `recommend : Ω₀ × (Fin T → ℝ) → SignVec K`. `PolicyFamily.{u} K := ∀ (T : ℕ), K ≤ T → Policy.{u} K T` (line 1103). | **Exact match.** Covers deterministic policies, arbitrary hidden-state / continuous-seed randomized policies, and (via inverse-CDF realization on `[0,1]^{T+1}` for finite discrete choices `Fin K` and `SignVec K`) all causal behavioral Markov-kernel policies. |
| Let $p_{A,T}(\mu)$ be the probability of at least one wrong sign, including learner randomness | `Policy.errorEvent A μ := {ω | A.recommend ω ≠ trueSign μ}` (line 1126) and `Policy.errorProb A μ := (A.law μ (A.errorEvent μ)).toReal` (line 1133), proved equal to `A.streamErrorProb μ` (line 1824) integrating over both `A.ν₀` and `streamProdMeasure μ`. Function inequality on `Fin K → Bool` is logically equivalent to `∃ i : Fin K, A.recommend ω i ≠ trueSign μ i`. | **Exact match.** |
| A family $A = (A_T)$ is consistent if $p_{A,T}(\mu) \to 0$ at every admissible $\mu$; its rules cannot use $\mu$ | `Consistent A := ∀ μ : Fin K → ℝ, Admissible μ → Tendsto (fun T => if hT : K ≤ T then (A T hT).errorProb μ else 0) atTop (nhds 0)` (lines 1149–1151). `PolicyFamily K` takes no $\mu$ parameter, enforcing that rules cannot depend on $\mu$; the `else 0` branch for $T < K$ does not affect `atTop`. | **Exact match.** |
| $\Gamma_A(\mu) = \liminf_{T \to \infty} \frac{1}{T}\log\frac{1}{p_{A,T}(\mu)}$, with zero error corresponding to an infinite exponent | `negLog p : ℝ≥0∞ := if p ≤ 0 then ⊤ else ENNReal.ofReal (Real.log (1 / p))` (lines 1153–1154) and `exponent A μ : ℝ≥0∞ := Filter.liminf (fun T => if hT : K ≤ T then negLog ((A T hT).errorProb μ) / (T : ℝ≥0∞) else 0) atTop` (lines 1156–1158). Since `0 ≤ errorProb ≤ 1`, $p = 0$ maps to `⊤ / (T : ℝ≥0∞) = ⊤` for all $T \ge K \ge 2$, and $p \in (0, 1]$ maps to `ENNReal.ofReal (Real.log (1 / p) / T)` in natural logarithm (`Real.log`). | **Exact match.** |
| Static oracle exponent $\Gamma_{\mathrm{sp}}(\mu) = 1/(2\sum_i \mu_i^{-2})$ | `staticOracleExponent μ := 1 / (2 * ∑ i : Fin K, ((μ i) ^ 2)⁻¹)` (lines 42–43). Target 7 certifies `staticOracleExponent μ < (1 / 2) * minSq _ μ` for every admissible $\mu$ and the strict chain `1/(2K) < 2K/(K+1)^2 < 1/2` on `{-1, +1}^K`. | **Exact match.** |
| Question: $\exists A^\star \text{ consistent } \forall \mu : \Gamma_{A^\star}(\mu) = \sup_{A \text{ consistent}} \Gamma_A(\mu)$ | `supConsistentExponent.{u} K μ := sSup {r : ℝ≥0∞ | ∃ A : PolicyFamily.{u} K, Consistent A ∧ r = exponent A μ}` (lines 1160–1161). Target 7 (`mainDisproof.{u}`, first conjunct, lines 4401–4403) proves `∀ {K : ℕ}, 2 ≤ K → ¬ ∃ A : PolicyFamily.{u} K, Consistent A ∧ ∀ μ, Admissible μ → exponent A μ = supConsistentExponent.{u} K μ`. | **Exact match.** |

---

## Certified Targets (`targets.json`, exact order)

| # | Declaration (`FrontierRL.Thresholding348.Certificate`) | Mathematical content verified |
| --- | --- | --- |
| 1 | `checkedModelAndPreliminaryLemmas` (`modelAndPreliminaryLemmas`) | Exact $K$-stream coupling (Lemma 2.2: `runStreams_map_eq_policyLaw`, `streamErrorProb_eq_errorProb`), Radon–Nikodym change of measure for sequential Gaussian laws (Lemma 3.1(1)), single-step noise moments $\mathbb{E}[|\xi_t|] = \sqrt{2/\pi}$ and $\mathbb{E}[\xi_t^2] = 1$ (Lemma 3.1(2)), bounded-weight martingale-difference isometry and Cauchy–Schwarz bound (Lemma 3.1(4)), indicator exponential Jensen inequality (Lemma 3.2), and Gaussian Chernoff / linear-shift tail bounds (Lemma 3.3). |
| 2 | `checkedConsistentUpperBound` (`consistentUpperBound`) | Proposition 4.1: for every $K \ge 2$, every consistent family $A$, and every admissible $\mu$, `exponent A μ ≤ ENNReal.ofReal ((1 / 2) * minSq _ μ)`. |
| 3 | `checkedSequentialCertificationFamily` (`sequentialCertificationFamily`) | Proposition 4.2: for every $K \ge 2$ and sign vector $s$, the explicit deterministic family `seqCertFamily hK s` is globally consistent on all admissible $\mu$ and attains `ENNReal.ofReal ((1 / 2) * minSq _ μ) ≤ exponent (seqCertFamily hK s) μ` on the entire orthant `trueSign μ = s`. |
| 4 | `checkedExactPointwiseSupremum` (`exactPointwiseSupremum`) | Theorem 1: exact equality `supConsistentExponent.{u} K μ = ENNReal.ofReal ((1 / 2) * minSq _ μ)` for every $K \ge 2$ and admissible $\mu$, attained by `seqCertFamily hK (trueSign μ)`. |
| 5 | `checkedHypercubeBayesLowerBound` (`hypercubeBayesLowerBound`) | Theorem 2 (Part 1): for every $K \ge 2$, $T \ge K$, and adaptive randomized policy $A : \text{Policy } K\; T$, `2^(-K) * exp(-(2K/(K+1)^2) T - 3√T - 2) ≤ hypercubeAvgError A`. |
| 6 | `checkedHypercubeMinimaxCeiling` (`hypercubeMinimaxCeiling`) | Theorem 2 (Part 2): for every $K \ge 2$ and policy family $A$, there exists $s \in \text{SignVec } K$ with `exponent A (signVecToMean s) ≤ ENNReal.ofReal (2K / (K+1)^2)`. |
| 7 | `checkedMainDisproof` (`mainDisproof`) | Corollary 6.1 (verbatim disproof of FRL-348 for every $K \ge 2$) together with the strict separation `staticOracleExponent μ < (1 / 2) * minSq _ μ` and hypercube chain `1/(2K) < 2K/(K+1)^2 < 1/2`. |

---

## Remaining Bridge and Honest Scope Notes

- **Formal bridge for the frozen question:** **None.** Every component of the binary question in `FRL-348/v1/question.json`—independent unit-variance Gaussian streams, exact sequential equivalence, adaptive randomized fixed-budget policies, all-sign error probability, consistency on $(\mathbb{R}\setminus\{0\})^K$, extended-real $\liminf$ exponent with $p = 0 \mapsto +\infty$, pointwise supremum over consistent families, and strict negation for every $K \ge 2$—is formally proved inside Lean 4 with standard axioms only.
- **Minor technical notes:**
  1. **Universe polymorphism:** `Policy.{u}`, `PolicyFamily.{u}`, `supConsistentExponent.{u}`, and all 7 certificate theorems in `FrontierRL.Thresholding348.Certificate` are universe-polymorphic in `u`. Because `seqCertFamily.{u}` uses `Ω₀ = PUnit.{u + 1}` and `consistent_exponent_le` holds at every universe `u`, the pointwise supremum `supConsistentExponent.{u} K μ` equals `ENNReal.ofReal ((1 / 2) * minSq _ μ)` independently of `u`. The terminal `example` lines instantiate a fresh universe level (elaborating at `u = 0`, where `Type 0` already contains all standard Polish/Borel probability spaces), while the certified theorems themselves hold at every universe `u`.
  2. **Behavioral vs. exogenous-seed randomization:** `Policy.{u} K T` models learner randomness via an arbitrary measurable probability space $(\Omega_0, \nu_0)$. Any causal behavioral policy specified by measurable round-by-round transition kernels into the finite sets $\Delta(\mathrm{Fin}\ K)$ and $\Delta(\mathrm{SignVec}\ K)$ factors measurably through $(\Omega_0, \nu_0) = ([0, 1]^{T+1}, \mathrm{Leb}^{\otimes (T+1)})$ via inverse-CDF sampling on finite discrete spaces; thus behavioral policies are strictly subsumed by `Policy.{0} K T`.
  3. **Tie-breaking in `argminArm`:** In `Solution.lean` (line 3405), `argminArm` uses `Classical.choose` on `Finset.exists_min_image` to select a deterministic minimizer of the Phase-1 pull counts (measurability holds immediately because `Fin K → ℕ` is countable/discrete). The prose manuscript specifies the smallest index attaining the minimum, which has the identical property $K \cdot n_J^{(1)} \le t_1$.
  4. **Unused `hT : K ≤ T` inside `hypercube_avg_error_lower_bound`:** Line 4050 records `have _ : K ≤ T := hT` because the algebraic and measure-theoretic proof of Theorem 2(1) in Lean holds for every $T \in \mathbb{N}$ (not merely $T \ge K$); keeping `K ≤ T` in the target signature matches the frozen domain $T \ge K$ verbatim.
  5. **Supplementary prose remarks outside Lean:** Two supplementary remarks in `manuscript.md`—the scaling-invariance observation on $\{c s : s \in \{-1, +1\}^K\}$ for $c > 0$ and the sharpness remark that the greedy policy $\arg\min_i |Y_i(t-1)|$ achieves exponent $\frac{2K}{(K+1)^2}$ on $\{-1, +1\}^K$—lie outside the Lean certificate and are not required to resolve FRL-348.
  6. **Peer review status:** Independent human peer review and priority confirmation remain pending.
