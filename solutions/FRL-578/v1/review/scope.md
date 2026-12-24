# Formal-to-Informal Correspondence Audit · FRL-578

This review audits `Solution.lean` (`15,702` lines, `891,645` bytes, SHA-256 `be996bae92f15c7270d30a2cd73ebdbeb0121bc4ce8ee4a41629409f7ed5e581`) against the frozen specification in `questions/FRL-578/v1/question.json` (SHA-256 `62f1cb04ba211f8bee1ea443f783a98097fbad20cf04e5827d64fb20a1950493`).

## Independent Replay and Hygiene Verdict

**PASS (exact match on replay; large-proof asset-limit pin required upon promotion).**

- **Replay command:** Read-only in-memory call to `publication.certificates.compile_file` invoking pinned Lean 4.24.0 (`797c613eb9b6d4ec95db23e3e00af9ac6657f24b`, Mathlib `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`) with flags `--trust=0 -M3600 -j2 -DwarningAsError=true` (`173.01s` wall-clock).
- **Exit status:** `exit_code = 0`, empty `stderr`, zero warnings.
- **Receipt parity:** Exact match against saved `verification.json` on `source_sha256`, `lean`, `mathlib`, `checks`, `axioms`, `stdout`, `stderr`, and `exit_code`.
- **Target ordering:** All 7 certified targets in `targets.json` match the 7 `example` / `#print axioms` declarations at lines 15689–15702 of `Solution.lean` in exact order.
- **Axioms:** Strictly `["propext", "Classical.choice", "Quot.sound"]` across all 7 certified targets.
- **Hygiene audit:**
  - `set_option autoImplicit false` at line 13; only standard Mathlib imports (lines 1–11).
  - Token scan on proof body (comments stripped): zero occurrences of `sorry`, `admit`, `unsafe`, `axiom`, `partial`, `extern`, `run_cmd`, `macro`, `elab`, `native_decide`, `implemented_by`, `csimp`, `local instance`, `opaque`, or block comments `/-` / `-/`. Only the 7 terminal `#print axioms` commands contain `#` or `axioms`.
  - UTF-8 clean; zero hits against `quality.boundary.BANNED`.
- **Asset-size note (`quality.boundary.asset_limit`):** `Solution.lean` is **`891,645` bytes** (`~870.7 KiB`), which exceeds the default `250 * 1024 = 256,000` byte threshold in `quality.boundary.asset_limit`. Promotion into the publication repository requires adding an explicit size and SHA-256 digest pin in `quality/boundary.py`, following the existing large-proof precedents (`FRL-084`: `1,300,641` B; `FRL-202`: `762,612` B; `FRL-086`: `334,835` B; `FRL-318`: `327,323` B; `FRL-321`: `257,131` B).

---

## Line-by-Line Correspondence Against `question.json`

| Frozen clause (`question.json`) | Formal counterpart in `Solution.lean` | Audit verdict |
| --- | --- | --- |
| $K \ge 3$ arms with fixed reward laws on $[-1, 1]$ and strictly decreasing means $\mu_1 > \dots > \mu_K$ | `structure Instance` (lines 31–41): `K : ℕ`, `hK : 3 ≤ K`, `ν : Fin K → Measure ℝ` (Borel `MeasurableSpace ℝ`), `hprob : ∀ a, IsProbabilityMeasure (ν a)`, `hsupp : ∀ a, ν a (Set.Icc (-1 : ℝ) 1)ᶜ = 0`, `hmean : StrictAnti (fun a : Fin K => ∫ x, x ∂(ν a))`. Arms are $0$-indexed (`arm0 = ⟨0, _⟩` is optimal arm $1$; `suboptArms = {j | arm0 < j}` is $\{2, \dots, K\}$). | **Exact match.** Non-vacuous (e.g., any $K \ge 3$ Rademacher or Bernoulli arms with strictly decreasing means). |
| Start all logits at zero; softmax policy $\pi_t$ | `origMeasure 0` and `trajTheta 0 ω 0 = 0` (`(0 : Fin inst.K → ℝ)`, lines 367, 2307); `softmax θ a = Real.exp (θ a) / ∑ b, Real.exp (θ b)` (lines 148–154). | **Exact match.** |
| Draw two arms $I, J$ independently from current softmax; sample independent rewards $X \sim \nu_I$, $Y \sim \nu_J$ even if $I = J$ | `origStepKernel` (lines 2283–2287) via `weightedStepKernel` (lines 1868–1908): assigns weight `softmax θ i * softmax θ j` to `Measure.dirac (i, j) × ((ν i).prod (ν j))` for every `(i, j) : Fin K × Fin K`, including diagonal `i = j`. Trajectory measure `origMeasure 0` is constructed via Mathlib's Ionescu–Tulcea `Kernel.traj` (lines 1366–1383, 2307). At step `t ≥ 0`, `ω (t + 1)` is drawn from `origStepKernel (trajTheta 0 ω t)` (`mc_lintegral_succ`, lines 1392–1435); coordinate `ω 0 = defaultStep` is unused initial padding. | **Exact match.** |
| Update logits by $(\eta d / 2)(X - Y)(e_I - e_J)$ with fixed $\eta > 0$ and $d \in \{1, 1/2\}$ (no std division, single update per group, no replay or reference penalty) | `d : ℝ`, `hd : d = 1 ∨ d = 1 / 2`, `η : ℝ`, `hη_pos : 0 < η` (lines 38–41); `s := inst.η * inst.d / 2` (line 59); `stepDelta z a := (if a = z.1.1 then s * (z.2.1 - z.2.2) else 0) - (if a = z.1.2 then s * (z.2.1 - z.2.2) else 0)` (lines 318–320); `trajTheta θ₀ ω (t + 1) a = trajTheta θ₀ ω t a + stepDelta (ω (t + 1)) a` (lines 367–369). | **Exact match.** *(Note: `lean_notes.md` informally omits `/2` in one prose equation, whereas `Solution.lean` implements `η * d / 2` verbatim.)* |
| Expected cumulative regret $R_T$ over $T$ rounds charging $\mu_1 - (\mu_I + \mu_J)/2$ per round, averaged over all arm and reward draws | `roundRegret z := armMean arm0 - (armMean z.1.1 + armMean z.1.2) / 2` (lines 2417–2418); `regret T := ∫ ω, (∑ t ∈ Finset.range T, roundRegret (ω (t + 1))) ∂(origMeasure 0)` (lines 2454–2455). Proved equal to `∑ t ∈ range T, ∫ ω, stateRegret (trajTheta 0 ω t) ∂(origMeasure 0)` (`regret_eq_sum_stateRegret`, line 2524) and bounded below by `DeltaMin / K > 0` for `T ≥ 1` (`regret_pos`, line 2557), so `Real.log (inst.regret T)` never encounters `Real.log 0`. | **Exact match.** |
| Pairwise Cramér exponent $\lambda(i, j) \in (0, \infty]$ as positive root of $\mathbb{E}\exp(-d\lambda(X_i - X_j)/2) = 1$ (or $+\infty$ if none), and $\Lambda = \min_{2 \le j \le K}\sum_{i < j}\lambda(i, j)$ | `pairMGF i j u := ∫ p, Real.exp (-u * (p.1 - p.2)) ∂((ν i).prod (ν j))` (lines 394–395); `lambdaPair i j : ℝ≥0∞` returns `ENNReal.ofReal (Classical.choose h)` when `∃ lam > 0, pairMGF i j (d * lam / 2) = 1` else `⊤` (lines 758–761). Strict convexity (`pairMGF_strictConvex`, line 592) and `pairMGF_le_one_iff` (line 842) prove uniqueness of the positive root for every `i < j`. `lambdaSum j := ∑_{i < j} lambdaPair i j` (line 1094), `LambdaENN := suboptArms.inf' _ lambdaSum` (line 1097), `Lambda := LambdaENN.toReal` (line 1100). | **Exact match.** `ℝ≥0∞` arithmetic propagates `⊤` faithfully through finite sums and `inf'`. |
| For every fixed instance with finite $\Lambda$ and fixed finite $\eta > \Lambda / K$, $\lim_{T \to \infty}\frac{\log R_T}{\log T} = 1 - \frac{\Lambda}{K\eta}$ | `mainRegretExponent` (lines 15671–15675): `∀ (inst : Instance), inst.LambdaENN ≠ ⊤ → inst.Lambda / (inst.K : ℝ) < inst.η → Tendsto (fun T : ℕ => Real.log (inst.regret T) / Real.log (T : ℝ)) atTop (nhds (1 - inst.Lambda / ((inst.K : ℝ) * inst.η)))`. | **Exact match.** Ratio `Real.log (regret T) / Real.log T` is invariant under logarithm base. |

---

## Certified Targets (`targets.json`, exact order)

| # | Declaration (`FrontierRL.TwoDrawPG578.Certificate`) | Mathematical content verified |
| --- | --- | --- |
| 1 | `checkedUltrametricAndCoupling` (`ultrametricAndCoupling`) | Cauchy–Schwarz ultrametric inequality $\min(\lambda(i, k), \lambda(k, j)) \le \lambda(i, j)$ ($i < k < j$), exact geometric holding-time stuttering identity for `ENNReal.ofReal (inst.regret T)` (`ofReal_regret_eq_stutter`), and ruin monotonicity `orig_ruin_le_jump_ruin`. |
| 2 | `checkedRegretToRuinReduction` (`regretToRuinReduction`) | Proposition 2.4: for $0 < \rho < 1$ and $0 < \varepsilon < \min(\rho, 1 - \rho)$, an exponential hitting-tail bound $\mathbb{P}(\exists\, t : D(\theta_t) \ge m) \le C_R e^{-m(\rho - \varepsilon)}$ implies $\limsup_{T \to \infty} \frac{\log R_T}{\log T} \le 1 - \rho + \varepsilon$. |
| 3 | `checkedInfiniteHorizonRuinBound` (`infiniteHorizonRuinBound`) | Theorem 3.1: for every $\Lambda < \infty$, every $\eta > 0$, and $0 < \varepsilon < 1/10$, $\mathbb{P}^{\text{jump}}(\exists\, n : D(\hat{\theta}_n) \ge m) \le C_R e^{-m(\Lambda/(K\eta) - \varepsilon)}$ for all $m \ge 0$. |
| 4 | `checkedUpperRegretExponent` (`upperRegretExponent`) | Corollary 3.7: for $\Lambda < \infty$ and $\eta > \Lambda / K$, eventually $\frac{\log R_T}{\log T} \le 1 - \frac{\Lambda}{K\eta} + \varepsilon$. |
| 5 | `checkedWarmStartAndTubeSurvival` (`warmStartAndTubeSurvival`) | Phase 1 greedy warm-start into `coneSlice j C_cone` with positive probability (`warm_start_lemma`), plus Phase 2 tilted tube survival $\ge 1/2$ under `tiltedMeasure` and untilted lower bound $\ge \frac{1}{2}\exp(-(\Lambda/\eta)(1+\varepsilon)U)$ under `jumpMeasure`. |
| 6 | `checkedLowerRegretExponent` (`lowerRegretExponent`) | Proposition 4.3: for every $\Lambda < \infty$ and $\eta > 0$, eventually $1 - \frac{\Lambda}{K\eta} - \varepsilon \le \frac{\log R_T}{\log T}$. |
| 7 | `checkedMainRegretExponent` (`mainRegretExponent`) | Main theorem resolving FRL-578 verbatim: exact limit $\lim_{T \to \infty} \frac{\log R_T}{\log T} = 1 - \frac{\Lambda}{K\eta}$ for all $\Lambda < \infty$ and $\eta > \Lambda / K$. |

---

## Formalization Architecture and Honest Scope Notes

- **Formal bridge for the frozen question:** **None.** Every clause of `FRL-578/v1/question.json` is formalized directly inside Lean 4.24.0 with standard axioms only.
- **Technical refinements vs. prose draft:**
  1. *Stuttering coupling (`stuttering_coupling`, line 3141):* Rather than constructing random original-clock jump times $T_n$ on the original probability space and proving conditional independence via $\pi$-$\lambda$, `Solution.lean` establishes the exact functional coupling identity by induction on $T$ between `origMeasure` and `jumpMeasure` paired with the recursive finite-horizon geometric expectation `geomExpect`. This directly implies both `orig_ruin_le_jump_ruin` and `ofReal_regret_eq_stutter` without auxiliary hitting-time filtrations.
  2. *Ruin event wording:* Targets 1, 2, and 3 state the ruin tail for the hitting event `{ω | ∃ n, m ≤ Dgap (trajTheta 0 ω n)}` (equivalently $\{\sigma_m < \infty\}$) rather than $\{\sup_n D(\hat{\theta}_n) \ge m\}$. Because $\{\sigma_m < \infty\} \subseteq \{\sup_n D_n \ge m\} \subseteq \{\sigma_{m - \delta} < \infty\}$ for all $\delta > 0$, both carry identical exponential rates, and Target 7 (`mainRegretExponent`) depends only on `inst.regret T`.
  3. *Tilted drift without differentiation under the integral:* `tilted_mean_gap_pos` (line 911) derives $\tilde{\delta}_{i, j} > 0$ directly from the strict inequality $1 + z < e^z$ ($z \neq 0$) rather than differentiating $\phi_{i, j}$.
  4. *Broader validity of Targets 3 and 6:* Both `infiniteHorizonRuinBound` and `lowerRegretExponent` are proved for every $\eta > 0$ with $\Lambda < \infty$ (without requiring $\eta > \Lambda / K$).
  5. *Supplementary prose examples:* The concrete $K = 3$ closed-form example and the $K = 4$ global-linear-supermartingale obstruction in `summary.md` and `exercise.md` are explanatory illustrations outside the formal certificate and are not required to certify FRL-578.
  6. *Human review:* Independent human peer review and literature priority confirmation remain pending.
