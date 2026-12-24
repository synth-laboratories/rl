# Formal-to-Informal Correspondence Audit · FRL-330

This review audits `Solution.lean` (`4,053` lines, `255,871` bytes, SHA-256 `9e11cb65494272d124f9c328a819f01f5056d6a9acf0d8932fef2c0ae9962102`) line-by-line against the frozen specification in `questions/FRL-330/v1/question.json` (SHA-256 `7699da17054dfdcc7d03edf1edf714c313b716f5d009e06ba4583a07db9e434c`).

## Independent Replay and Hygiene Verdict

**PASS (exact match, zero diff).**

- **Replay command:** Read-only call to `publication.certificates.compile_file` invoking pinned Lean 4.24.0 (`797c613eb9b6d4ec95db23e3e00af9ac6657f24b`, Mathlib `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`) with flags `--trust=0 -M3600 -j2 -DwarningAsError=true Solution.lean` (elapsed `45s`).
- **Exit status:** `exit_code = 0`, empty `stderr`, zero warnings.
- **Receipt parity:** Exact diff `{}` against saved `verification.json` on every field (`source_sha256`, `binary_sha256_on_review_host`, `mathlib_manifest_sha256`, `package_revisions`, `checks`, `axioms`, `stdout`, `stderr`, `exit_code`, `date`).
- **Target ordering:** All 7 certified targets in `targets.json` match the 7 `example` / `#print axioms` declarations at lines 4040–4053 of `Solution.lean` in exact order.
- **Axioms:** Strictly `["propext", "Classical.choice", "Quot.sound"]` across all 7 certified targets.
- **Hygiene & asset bounds:**
  - `set_option autoImplicit false` (line 24); only standard Mathlib imports (lines 1–22).
  - Zero `/-` or `-/` block comments (`0` occurrences; `--` line comments only).
  - Token scan on proof body (pre-suffix, `--` line comments stripped): zero occurrences of `sorry`, `admit`, `unsafe`, `axiom`, `axioms`, `partial`, `extern`, `run_cmd`, `macro`, `elab`, `native_decide`, `implemented_by`, `csimp`, or stray `#`.
  - Asset size `255,871` bytes `<= 256,000` bytes (`250 KiB` default cap, `129` bytes of headroom), passing `quality.boundary.check_content("solutions/FRL-330/v1/lean/Solution.lean", data)` natively without any size exception and with zero banned matches.

---

## Line-by-Line Correspondence Against `question.json`

| Frozen clause (`question.json`) | Formal counterpart in `Solution.lean` | Audit verdict |
| --- | --- | --- |
| Parameter domain: integers $d \ge 2$ and $d \le K \le 2^d$ | `hd : 2 ≤ d`, `hK_lo : d ≤ K`, `hK_hi : K ≤ 2 ^ d` in `theorem1_finite_T` (line 3670), `theorem1_minimaxSup` (line 3788), `theorem1_liminf_real` (line 3800), `theorem1_liminf_ereal` (line 3819), and `Certificate.mainTheorem` (lines 3987–4014). | **Exact match.** |
| Fixed set $X \subset \mathbb{R}^d$ of $K$ distinct action vectors spanning $\mathbb{R}^d$, known to the learner | `ActionSet d K` (lines 83–86) with `arms : Finset (Vec d)` (`Finset` enforces distinctness), `card_eq : arms.card = K`, and `span_eq_top : Submodule.span ℝ (arms : Set (Vec d)) = ⊤`. In `theorem1_finite_T`, `∃ X : ActionSet d K, ∀ T, d ^ 2 ≤ T → ...` constructs $X = X(d, K)$ independently of $T$. | **Exact match.** |
| At each of $T$ rounds, environment selects $\theta_t \in \mathbb{R}^d$ before learner chooses $x_t \in X$, with $\|x \cdot \theta_t\| \le 1$ for all $x \in X$; environment may depend on the past | `FullHist X t := Fin t → Vec d × X.Arm × ℝ` (line 265), `ObsHist X t := Fin t → X.Arm × ℝ` (line 268), and `ValidEnv X T` (lines 299–308) with Markov kernels `lossKernel t : Kernel (FullHist X t.1) (Vec d)` satisfying `lossBounded : ∀ᵐ θ ∂(lossKernel t H), ∀ x ∈ X.arms, \|dot x θ\| ≤ 1`. In `valBack` (lines 497–505), `lossKernel t H` does not depend on $x_t$, and `π.prob t (obsOfFull H) a` depends only on past `(x_s, y_s)` and not on $\theta_t$. | **Exact match.** |
| Only feedback is scalar $y_t \in [-1, 1]$ with conditional mean $x_t \cdot \theta_t$ given past, loss vector, and selected action, also allowing exact scalar losses; losses may be randomized | `ValidEnv.fbKernel t : Kernel (FullHist X t.1 × Vec d × X.Arm) ℝ` with `fbBounded : ∀ᵐ y, y ∈ Set.Icc (-1 : ℝ) 1` and `fbMean : ∫ y, y ∂(fbKernel t (H, θ, x)) = dot x.1 θ` (conditioned on `∀ a ∈ X.arms, \|dot a θ\| ≤ 1`). Both `rademacherEnv` (lines 387–405, randomized $\{-1, +1\}$ feedback) and `exactLossEnv` (lines 407–426, deterministic $y_t = x_t \cdot \theta_t$) are explicitly proved to inhabit `ValidEnv X T`, and `modelAndYaoReduction` certifies `exactLossEnv` directly. | **Exact match.** |
| Policies knowing $X$ and $T$ (including randomized behavioral and random-seed policies) | Unified universe-polymorphic `Policy.{u} X T` (lines 444–452) combining an arbitrary probability space `(Seed : Type u, ν)` with measurable behavioral kernels `prob : Seed → (t : Fin T) → ObsHist X t.1 → X.Arm → ℝ` summing to $1$ on `X.Arm`. Both `BehavioralPolicy` (lines 428–432, embedded via `BehavioralPolicy.toPolicy`, line 463) and `RandomSeedPolicy.{u}` (lines 434–440, embedded via `RandomSeedPolicy.toPolicy`, line 474) embed directly into `Policy.{u} X T`. | **Exact match (strictly general).** Unifies both behavioral and seed-based randomization at every universe level `u`. |
| Regret $R_T(\pi, \mathrm{env}) = \max_{x \in X} \mathbb{E}[\sum_{t=1}^T (x_t - x) \cdot \theta_t]$ | `valBack` (lines 497–505) computes exact backward-recursive expected cumulative loss difference for fixed $x^* \in X$; `expectedLossDiff` (line 578) integrates over seed measure `π.ν`; `regret` (line 600) takes `Finset.univ.sup' (X.univ_nonempty hK) (fun x => expectedLossDiff π env x)`. Sign convention matches loss minimization (`(x_t - x) · θ_t`) verbatim. | **Exact match.** |
| Supremum over action sets of minimax regret: $\mathcal{R}(d, K, T) = \sup_X \inf_\pi \sup_{\mathrm{env}} R_T(\pi, \mathrm{env})$ | `worstCaseRegret` (line 649, `sSup` over `ValidEnv X T`, proved bounded above in `[0, 2T]`), `minimaxRegret.{u}` (line 676, `sInf` over `Policy.{u} X T`, proved nonempty and bounded below by `0`), and `minimaxSup.{u}` (line 706, `sSup` over `ActionSet d K`, proved bounded above by `2T` and by the Exp3 bound `2√(2K max(1, log K))√T` at line 1446). | **Exact match.** |
| Asymptotic lower bound $\liminf_{T \to \infty} \mathcal{R}(d, K, T) / \sqrt{T} \ge c \sqrt{d \max\{1, \log(K/d)\}}$ for a positive universal constant $c$ | Proved with explicit universal constant $c = 1/400 > 0$ in four progressively stronger forms: fixed-$X$ finite-horizon bound (`theorem1_finite_T`, all $T \ge d^2$), normalized supremum bound (`theorem1_minimaxSup`, all $T \ge d^2$), `ℝ`-valued `Filter.liminf` (`theorem1_liminf_real`, backed by Exp3 `Filter.IsCoboundedUnder` witness), and `EReal`-valued `Filter.liminf` (`theorem1_liminf_ereal`). | **Exact match.** |

---

## Certified Targets (`targets.json`, exact order)

| # | Declaration (`FrontierRL.StructuredArms330.Certificate`) | Mathematical content verified |
| --- | --- | --- |
| 1 | `checkedModelAndYaoReduction` (`modelAndYaoReduction`) | Exact-loss environment witness `exactLossEnv`; Rademacher PMF positivity ($\ge 4^{-T}$) and normalization ($= 1$); Kuhn behavioral reduction (`lemma1_behavioral_reduction`); unified `Policy.{u}` Yao reductions for `worstCaseRegret` and `minimaxRegret`; and self-contained Exp3 upper bounds on `minimaxRegret` and `minimaxSup / √T`. |
| 2 | `checkedInfoTheoryLemmas` (`infoTheoryLemmas`) | Log-sum inequality (Lemma 2(a)), event data processing (Lemma 2(b)), joint convexity of binary KL (Lemma 2(c)), binary KL lower bounds $p \log(1/q) - \log 2$ and $2(p - q)^2$ (Lemma 3(a)–(b)), Pinsker's inequality for $[0, 1]$-valued functions (Lemma 3(c)), and Rademacher KL quadratic bound $\frac{4}{3}(a - b)^2$ on $[-1/2, 1/2]$ (Lemma 4). |
| 3 | `checkedSimplexBaseBound` (`simplexBaseBound`) | Theorem A: for all $d \ge 2$, $K \ge d$, $T \ge d^2$, `simplexActionSet d K` achieves `minimaxRegret ≥ (√6 / 32) √(d T)`. |
| 4 | `checkedQuadraticPolynomialCode` (`quadraticPolynomialCode`) | Lemma 5: for every prime $p \ge 5$, `quadCodeSet p` has exact cardinality $p^3$, unit $\ell_2$-norm, and pairwise inner products in $[0, 2/p]$. |
| 5 | `checkedStoppedPrefixKL` (`stoppedPrefixKL`) | Lemma 6: for every $T \ge 1$, deterministic policy $\pi$, bounded $\theta_0, \theta_1$, $\Delta > 0$, $w \ge 0$ dominating $(x \cdot (\theta_1 - \theta_0))^2 / \Delta^2$, and $B > 0$, $\mathrm{kl}(\mathbb{P}_1(S_T \ge B) \,\|\, \mathbb{P}_0(S_T \ge B)) \le \frac{4}{3}\Delta^2 B$. |
| 6 | `checkedProductCodeLowerBound` (`productCodeLowerBound`) | Theorem B: for $d \ge 2$, $K \le 2^d$, $m \ge 1$, prime $p \ge 5$, $m p^2 \le d$, $p^2 < K_0 \le p^3$, $K_0^m + d \le K$, and $T \ge d^2$, `productCodeActionSet` achieves `minimaxRegret > (3/100) m p √(T log(K_0 / p^2))`. |
| 7 | `checkedMainTheorem` (`mainTheorem`) | Self-contained Erdős proof of Bertrand's postulate, Lemma 7 (prime bracket and block primes), and Theorem 1 in all four forms (finite-$T$ fixed-$X$, `minimaxSup / √T`, `ℝ`-valued `Filter.liminf`, and `EReal`-valued `Filter.liminf`) with $c = 1/400$. |

---

## Remaining Bridge and Honest Scope Notes

- **Formal bridge for the frozen question:** **Zero mathematical gap.** Every structural assumption, quantifier order, sign convention, environment class, policy class, information-theoretic inequality, finite-field code property, stopped-prefix KL bound, Bertrand prime selection, and asymptotic `liminf` statement (both in `ℝ` and `EReal`) is machine-checked directly in Lean 4.24.0 under standard axioms only.
- **Explicit model-representation and scope notes:**
  1. *Natural logarithm convention:* `Solution.lean` uses Mathlib's natural logarithm `Real.log`, matching Shinji Ito (NeurIPS 2024) and the standard convention of `question.json`. For any fixed logarithm base $b > 1$, $\max\{1, \ln(K/d)\} \ge \min\{1, \ln b\} \max\{1, \log_b(K/d)\}$, so switching to base $b$ (for instance, base $2$, with $c_{\log_2} = \frac{\sqrt{\ln 2}}{400} > 0$) rescales the universal constant by a positive factor without changing the result.
  2. *Randomized feedback vs. exact scalar losses:* The frozen question explicitly specifies bounded scalar feedback in $[-1, 1]$ with conditional mean $x_t \cdot \theta_t$ (*"also allowing exact scalar losses. ... Losses may be randomized within the stated bounded observation model"*). Our lower-bound adversary uses stationary Rademacher feedback $y_t \in \{-1, +1\} \subset [-1, 1]$ with mean $x_t \cdot \theta$, which is explicitly inside `ValidEnv X T` alongside `exactLossEnv`. Note that if one restricted the environment class exclusively to **noiseless** exact-loss environments ($y_t = x_t \cdot \theta_t$ with zero noise) and stationary $\theta_t \equiv \theta$, a learner could solve for $\theta$ in $d$ rounds; non-trivial $\Omega(\sqrt{T})$ regret against exact-loss environments requires time-varying $\theta_t$ (which are also present in `ValidEnv X T` via `exactLossEnv`), whereas randomized bounded feedback already suffices under stationary $\theta_t \equiv \theta$.
  3. *Environment independence from learner's private seed:* In `ValidEnv X T`, the environment's kernels depend on the public interaction history `FullHist X t` (past $\theta_s, x_s, y_s$) and not on the learner's private randomization seed `ξ : π.Seed`, matching the standard adversarial bandit interaction model. Moreover, because the hard environments `rademacherEnv` are stationary and oblivious (depending neither on `FullHist` nor on `ξ`), the lower bound holds against both oblivious and adaptive environment classes.
  4. *Universe polymorphism on `Policy.{u}`:* `Policy.{u}`, `minimaxRegret.{u}`, `minimaxSup.{u}`, and `mainTheorem.{u}` are universe-polymorphic in `u`, so the lower bound applies uniformly across every universe level for the learner's private seed space.
  5. *External review status:* Independent human peer review and priority confirmation remain pending.
