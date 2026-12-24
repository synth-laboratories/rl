# Lean Correspondence & Scope Audit — FRL-500 v1

**Audit verdict:** **PASS — Full end-to-end correspondence verified, zero defects, 100% independent replay match.**  
**Audit date:** 2026-12-23  
**Frozen question:** [`FrontierRL-public/questions/FRL-500/v1/question.json`](../../../../questions/FRL-500/v1/question.json) (SHA-256 `9aab058a66ac5286d773b3f7447584df651e9da7a529f9109a2769468031f9d9`, commit `1b4de7eb551be8ea6482d131fe60d8b665d9c219`)  
**Lean certificate:** [`Solution.lean`](../lean/Solution.lean) (5,547 lines, 290,816 bytes, SHA-256 `f1ede9fd2de8e15f68c73841d18559dc8bc03f29f7b852064fbad136a58b124e`)

---

## 1. Line-by-Line Correspondence with the Frozen FRL-500 v1 Statement

Every mathematical object and quantifier in `question.json` was audited line-by-line against `Solution.lean`:

| Frozen FRL-500 v1 clause | Lean definition / lemma in `Solution.lean` | Audit verdict |
| --- | --- | --- |
| Integers $S \ge 1, A \ge 3, n \ge 1$; reals $\eta \ge 4, C \ge 4$ | Quantified universally in `minimaxUpperBound`, `hardInstanceAdmissibleAndGap`, `minimaxLowerBound`, `sharpMinimaxRate` ([L5475–L5530](../lean/Solution.lean#L5475-L5530)) | **Exact match.** No hidden sample-size threshold, parity restriction on $A$, or upper cap on $C$ in terms of $\eta$. |
| Full-support $\rho \in \Delta_{>0}([S])$ and full-support $b(\cdot \mid s) \in \Delta_{>0}([A])$ | `PosProb`, `PosPolicy` ([L33–L45](../lean/Solution.lean#L33-L45)); `Instance` ([L138–L141](../lean/Solution.lean#L138-L141)) | **Exact match.** Strict positivity `∀ i, 0 < p i` and normalization `∑ i, p i = 1`. |
| Arbitrary conditional reward laws $P_R(\cdot \mid s, a)$ on $[0, 1]$ with mean $r(s, a) = \mathbb{E}[R \mid s, a]$ | `RewardLaw` (`law : Measure ℝ`, `IsProbabilityMeasure law`, `law (Set.Icc 0 1)ᶜ = 0`), `RewardLaw.mean`, `RewardLaw.mean_mem_Icc`, `RewardLaw.var_le` ([L76–L136](../lean/Solution.lean#L76-L136)) | **Exact match.** Allows arbitrary Borel probability measures on $[0, 1]$ (discrete, continuous, singular, or mixed). |
| $n$ i.i.d. triples $(s_i, a_i, R_i)$ with $s \sim \rho$, $a \mid s \sim b(\cdot \mid s)$, $R \mid (s, a) \sim P_R(\cdot \mid s, a)$ | `sampleMeasure`, `sampleMeasure_isProbability`, `logMeasure := Measure.pi (fun _ : Fin n => sampleMeasure I)`, `logMeasure_isProbability` ([L147–L191](../lean/Solution.lean#L147-L191)) | **Exact match.** Exact product Borel probability measure on `Fin n → Fin S × Fin A × ℝ`. |
| General stochastic policies $\pi$, natural-log forward KL $\eta^{-1}\mathrm{KL}(b(\cdot \mid s) \| \pi(\cdot \mid s))$, and $J_I(\pi) = -\infty$ on zero mass | `Prob`, `Policy` (allowing zero entries), `FullSupport`, `klDivReal` (using `Real.log` = $\ln$), `objJContextReal`, `objJReal`, `objJ : EReal` (returning `⊥` if `¬ FullSupport π`) ([L30–L74](../lean/Solution.lean#L30-L74)) | **Exact match.** Because $\rho$ and $b$ have full support, zero mass on any $(s, a)$ yields $\mathrm{KL} = +\infty$ and $J_I(\pi) = -\infty$ (`⊥`). |
| Unique maximizer $\pi^*_I$ of $J_I$ over all policies | `existsUnique_optLambda`, `optLambda`, `optPolicyContext`, `optPolicy`, `objJContextReal_sub_eq_bregman`, `objJContextReal_eq_valV_iff`, `objJ_le_opt` ([L664–L877](../lean/Solution.lean#L664-L877)) | **Exact match.** Uniqueness and global optimality over all `Policy S A` (including zero-mass policies) are proved directly. |
| Single-optimal-policy coverage $C^*_I = \max_{s, a} \pi^*_I(a \mid s) / b(a \mid s) \le C$ constraining **only** $\pi^*_I$ | `InClass hA η C hη I := ∀ s a, (optPolicy ... s).1 a ≤ C * (I.b s).1 a` ([L982–L983](../lean/Solution.lean#L982-L983)) | **Exact match.** Equivalent to $\max_{s,a} \pi^*_I(a \mid s)/b(a \mid s) \le C$ since $b(a \mid s) > 0$. `Estimator.decide` outputs unconstrained `Policy S A`. |
| Excess risk $J_I(\pi^*_I) - J_I(\hat\pi)$ with $+\infty$ when $\hat\pi$ hits zero | `excessRisk : ℝ≥0∞` (`ENNReal.ofReal (optObjReal - objJReal)` if `FullSupport`, else `⊤`), `excessRisk_measurable` ([L949–L980](../lean/Solution.lean#L949-L980)) | **Exact match.** Since `objJ_le_opt` guarantees `optObjReal - objJReal ≥ 0`, `ENNReal.ofReal` never clips negative values; non-full-support outputs incur `⊤`. |
| Measurable randomized estimator $\hat\pi$ knowing $(b, \eta, C)$, supremum over $I \in \mathcal{I}(S, A, \eta, C)$, expectation over log and independent randomness | `Estimator S A n`, `expectedExcessRisk` (`∫⁻ p, excessRisk ... (E.decide I.b p) ∂(E.seedLaw.prod (logMeasure I n))`), `worstCaseRisk` (`⨆ I, ⨆ (_ : InClass ... I), ...`), `minimaxRiskENN` (`⨅ E, ...`), `minimaxRisk := minimaxRiskENN.toReal` ([L195–L204](../lean/Solution.lean#L195-L204), [L985–L997](../lean/Solution.lean#L985-L997)) | **Exact match** (see Section 3 for universe and measurability notes). Non-vacuity and finiteness (`minimaxRiskENN ≠ ⊤`, `InClass` nonempty) are proved explicitly. |
| Sharp minimax rate uniformly over all parameters up to universal constants and $\mathrm{polylog}(e n S A \eta C)$ | `M`, `upperBoundExpr`, `Lm`, `minimax_upper_bound`, `minimax_lower_bound`, `minimax_sharp_order`, `sharpMinimaxRate` ([L206–L231](../lean/Solution.lean#L206-L231), [L2671–L2684](../lean/Solution.lean#L2671-L2684), [L5406–L5454](../lean/Solution.lean#L5406-L5454)) | **Exact match.** Proves $\frac{1}{2{,}211{,}840(\log(e n S A \eta C))^2} M \le \frac{1}{2{,}211{,}840 L_m^2} M \le \mathcal{R}_n \le \min\{1, \sqrt{\frac{CSA}{2(n+1)}}, \frac{\eta SAC^2}{8(n+1)}\} \le M$. |

---

## 2. Terminal Certificates & Independent Replay Receipt

The five terminal declarations in namespace `FrontierRL.ForwardKL500.Certificate` ([L5458–L5547](../lean/Solution.lean#L5458-L5547)) match [`targets.json`](file://`targets.json`) in exact source order:

| Declaration | Target Prop | Mathematical content verified |
| --- | --- | --- |
| `checkedForwardKLDuality` | `forwardKLDuality` | Existence & uniqueness of water-filling multiplier $\lambda^* > \max_a r_a$, exact Bregman excess-risk identity $J(\pi^*) - J(\pi) = \eta^{-1}\sum_a b_a \phi(\pi_a/\pi^*_a)$, and strong duality $V_b(r) = \min_{\lambda > \max r} F_b(\lambda; r) = F_b(\lambda^*; r)$ for all $A \ge 1, \eta > 0$. |
| `checkedMinimaxUpperBound` | `minimaxUpperBound` | Uniform log-free upper bound $\mathcal{R}_n \le \min\{1, \sqrt{\frac{CSA}{2(n+1)}}, \frac{\eta SAC^2}{8(n+1)}\} \le M(n, S, A, \eta, C)$ across all $S \ge 1, A \ge 3, n \ge 1, \eta \ge 4, C \ge 4$, via `constRefEstimator` and `pluginEstimator`. |
| `checkedHardInstanceAdmissibleAndGap` | `hardInstanceAdmissibleAndGap` | For every sign matrix $\sigma \in \{0, 1\}^{S \times m}$, `hardInstance ... σ` satisfies `InClass` ($C^* = C$), and the symmetric gap satisfies $v(1) - v(0) \ge \frac{1}{320}\min\{\Delta, \eta C \Delta^2\}$ across all regimes including $\frac{1}{\eta C} \ll \Delta \ll \frac{1}{\eta}$. |
| `checkedMinimaxLowerBound` | `minimaxLowerBound` | Uniform lower bound $\frac{1}{2{,}211{,}840\, L_m^2} M(n, S, A, \eta, C) \le \mathcal{R}_n$ and $L_m = \log(8\lfloor(A-1)/2\rfloor) < \log(e n S A \eta C)$ against all measurable randomized estimators, with zero integrability assumptions. |
| `checkedSharpMinimaxRate` | `sharpMinimaxRate` | Complete two-sided minimax rate sandwich combining `minimax_upper_bound`, `minimax_lower_bound`, `upperBoundExpr_le_M`, and $L_m < \log(e n S A \eta C)$. |

### Independent Replay Verification (2026-12-23)

1. **Byte-for-byte hash verification:**
   - `Solution.lean` on disk: `f1ede9fd2de8e15f68c73841d18559dc8bc03f29f7b852064fbad136a58b124e` (290,816 bytes, 5,547 lines).
   - `verification.json` `source_sha256`: `f1ede9fd2de8e15f68c73841d18559dc8bc03f29f7b852064fbad136a58b124e` — **exact match**.
2. **Hygiene & forbidden-token scan:**
   - `quality.boundary._scan_text("solutions/FRL-500/v1/lean/Solution.lean", data)`: **PASS**.
   - Manual regex audit: `0` occurrences of `sorry`, `admit`, `unsafe`, `partial`, `extern`, `macro`, `run_cmd`, `elab`, `native_decide`, `implemented_by`, or `Classical.epsilon`; `0` `axiom` declarations (`axiom` appears once in comment L5537); only option is `set_option autoImplicit false` (L22); only 20 standard Mathlib imports (L1–L20).
   - Every target in `targets.json` has an exact matching `example : <target> := <decl>` and `#print axioms <decl>` block at L5538–L5547.
3. **Independent in-memory execution of `publication.certificates.compile_file`:**
   - Command: `lean --trust=0 -M3600 -j2 -DwarningAsError=true Solution.lean` (58 s wall time, read-only replay without modifying `verification.json`).
   - Pinned Lean githash: `797c613eb9b6d4ec95db23e3e00af9ac6657f24b` (Lean 4.24.0, host binary SHA-256 `9544be237d91099efe1db8cb97d0c359fa13aa94f565e9972bfb8b63abbcb437`).
   - Pinned Mathlib commit: `f897ebcf72cd16f89ab4577d0c826cd14afaafc7` (manifest SHA-256 `d1208145605d20579ecc91977126e7647e0216a3f7b7d2b9a55d33d040bcd0b8`).
   - Exit code: `0`, `stderr: ""`.
   - Axioms for all 5 terminal declarations: `[propext, Classical.choice, Quot.sound]`.
   - Every non-date field of the replayed record matched `verification.json` **byte-for-byte**.

---

## 3. Modeling Conventions, Non-Vacuity Checks, and Prose-Only Content

### Audited modeling conventions (no soundness gap)
1. **Estimator seed universe (`Seed : Type` = `Type 0`):** Quantifying `Estimator.Seed` over `Type 0` encompasses all standard probability spaces (`Unit`, `[0, 1]`, `ℝ`, `ℕ → Bool`, any Polish space) while keeping `iInf` universe-well-typed in Lean. Moreover, for any fixed $b$, any $b$-dependent randomization over the finite-dimensional policy space `Policy S A` can be represented by a measurable map from a fixed `[0, 1]` Lebesgue seed; in Theorem 2, $b = b_{\text{hard}}$ is fixed deterministically anyway.
2. **Per-$b$ measurability of `Estimator.decide`:** Requiring measurability of `decide b : Seed × Log S A n → Policy S A` for each fixed `b : PosPolicy S A` defines a *larger* class of admissible estimators than joint measurability in `(b, Seed, Log)`. Proving Theorem 2 over this larger class is strictly stronger. Meanwhile, both explicit upper-bound estimators (`constRefEstimator` and `pluginEstimator`) are deterministic and continuous (hence jointly Borel measurable) in `(b, D)` as well as per-$b$ measurable.
3. **Non-vacuity & finiteness of `minimaxRisk`:** `InClass` is explicitly inhabited (by `2^{Sm} ≥ 2` hard instances via `hardInstance_inClass`, as well as constant-reward instances), so `worstCaseRisk` is never a vacuous supremum. Before applying `ENNReal.toReal` in `minimax_lower_bound` ([L5414–L5415](../lean/Solution.lean#L5414-L5415)), the proof explicitly establishes `minimaxRiskENN ≠ ⊤` from `minimax_upper_bound_enn`, ruling out any `⊤.toReal = 0` artifact.
4. **Arbitrary `[0, 1]` reward laws vs. discrete lower-bound support:** Theorem 1 (`laplace_coord_mse_bound`, [L2024–L2378](../lean/Solution.lean#L2024-L2378)) holds for *every* Borel probability law on $[0, 1]$ via cylinder partitioning into $2^n$ visit sets and product-measure Fubini (`integral_fintype_prod_eq_prod`). Theorem 2 proves `logMeasure_hardInstance_eq` ([L3838–L3885](../lean/Solution.lean#L3838-L3885)) showing that the continuous `Measure.pi` log measure of `hardInstance` equals the exact finite Dirac sum over `DiscLog S A n`, and performs the Bayes reduction directly in `ℝ≥0∞` with zero integrability assumptions on $\log(1/\hat\pi)$.

### What remains a written argument outside Lean
- **No gap in the frozen theorem itself:** Both the upper bound and the lower bound on the exact minimax risk `minimaxRisk` across the complete parameter domain $S \ge 1, A \ge 3, n \ge 1, \eta \ge 4, C \ge 4$ are verified end-to-end inside `Solution.lean`.
- **Supplementary written discussions outside the Lean certificate:**
  1. The birthday-paradox / high-count subsampling remark in `manuscript.md` showing why a $\mathrm{polylog}(A)$ factor at $n \asymp C A$ (large $\eta$) is structurally real rather than a proof artifact.
  2. The numerical verification suite (`referee_check.py`) and the worked 3-action comparison and empirical transition predictions in `exercise.md`.
- **Integration size note:** `Solution.lean` is 290,816 bytes, exceeding `quality/boundary.py`'s default `asset_limit` of `250 * 1024 = 256,000` bytes by 34,816 bytes. For future integration into `FrontierRL-public`, either add a pinned size limit in `quality/boundary.py` (following `MOTS_PROOF`, `MANYOPTIMAL_PROOF`, and `TRAJECTORY_PROOF`) or lightly compress ~35 KB of proof scripts and re-verify a new receipt.
- **Editorial status:** Human technical review and independent priority confirmation remain pending (**Lean submission · Human review pending**).
