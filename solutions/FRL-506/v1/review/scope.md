# Formal-to-Informal Correspondence Audit · FRL-506

This review audits `Solution.lean` (`6,596` lines, `326,937` bytes, SHA-256 `175c1d32980cd7d2740c75f3a8e3da983f89a2d6c2e4edbcff240c422885aa3c`) line-by-line against the frozen specification in `questions/FRL-506/v1/question.json` (SHA-256 `a04d708223d209ec37669fbd8378c662227e39ffbbc091a06eaa27dcad9ddab1`), the refereed proof draft, and the adversarial referee report.

## Independent Replay and Hygiene Verdict

**PASS (exact match, zero diff; asset-size pin note recorded below).**

- **Replay command:** Read-only call to `publication.certificates.compile_file` invoking pinned Lean 4.24.0 (`797c613eb9b6d4ec95db23e3e00af9ac6657f24b`, Mathlib `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`) with flags `--trust=0 -M3600 -j2 -DwarningAsError=true`.
- **Exit status:** `exit_code = 0`, empty `stderr`, zero warnings (`36.59` s standalone compile time).
- **Receipt parity:** Exact match against saved `verification.json` on every field (`source_sha256`, `binary_sha256_on_review_host`, `mathlib_manifest_sha256`, `package_revisions`, `checks`, `axioms`, `stdout`, `stderr`, `exit_code`).
- **Target ordering:** All `8` certified targets in `targets.json` match the `8` terminal `example` / `#print axioms` declarations at lines 6581–6596 of `Solution.lean` in exact order.
- **Axioms:** Strictly `["propext", "Classical.choice", "Quot.sound"]` across all `8` certified targets.
- **Hygiene & boundary scan:**
  - `set_option autoImplicit false` (line 7); only standard Mathlib imports (lines 1–5).
  - Full-file scan (comments stripped): zero occurrences of `sorry`, `admit`, `axiom`, `unsafe`, `partial`, `extern`, `run_cmd`, `macro`, `elab`, `native_decide`, `implemented_by`, `csimp`, or block comments `/-`. The only `#` and `axioms` tokens appear in the exact 8 terminal `#print axioms` lines (6582–6596).
  - `quality.boundary._scan_text` and `quality.boundary.BANNED` pass with zero matches across `Solution.lean`, `targets.json`, `verification.json`, and all 7 editorial package files.
- **Asset-size cap note:** Standalone `Solution.lean` is **`326,937` bytes** (`6,596` lines), which exceeds the default `256,000`-byte (`250 * 1024`) asset limit in `quality/boundary.py` (while remaining smaller than existing pinned single-file certificates such as `FRL-318` at `327,323` B and `FRL-086` at `334,835` B). If promoted to public publication, `quality/boundary.py` requires a pinned size and SHA-256 entry for `solutions/FRL-506/v1/lean/Solution.lean`.

---

## Line-by-Line Correspondence Against `question.json`

| Frozen clause (`question.json`) | Formal counterpart in `Solution.lean` | Audit verdict |
| --- | --- | --- |
| Finite nonempty $S, A, E$, starting state $s_0 \in S$, finite list of rational transition kernels $P_e(s, a) \in \Delta_\mathbb{Q}(S)$ on the same states and actions | `RationalMEMDP` (lines 19–35): finite nonempty `S`, `A`, `E` with `[Fintype]`, `[DecidableEq]`, `[Nonempty]`, `s₀ : S`, `P : E → S → A → S → ℚ`, `P_nonneg`, `P_sum_one`. `memdpOfMinsky M` (lines 1837–1845) instantiates `S := MState M.Q` (size $258 + 3|Q|$), `A := Act := Fin 2` (`card_Act = 2`), `E := Env := Fin 4 × Fin 4` (`card_Env = 16`), `s₀ := .start`, and rational `memdpP M`. | **Exact match.** Every transition weight is an explicit rational in $[0, 1] \cap \mathbb{Q}$ and sums to $1$ for every $(e, s, a)$. |
| Adversary selects a single hidden $e \in E$ fixed throughout the infinite run | `pathMeasure` (lines 655–663) constructs the canonical Ionescu–Tulcea measure on `Runs S A := Π n : ℕ, S × A` via Mathlib's `ProbabilityTheory.Kernel.traj` for a fixed kernel `M.P e`, proved to be a probability measure (`pathMeasure_isProbabilityMeasure`, lines 665–680) with exact cylinder weights (`pathMeasure_cyl`, lines 846–867). | **Exact match.** |
| Common randomized strategy $\sigma$ using the entire history of observed states and its own past actions in sequence; no finite memory restriction | `Hist S A k` (lines 49–51) encodes `(s_0, a_0, ..., a_{k-1}, s_k)`; `Strategy S A` (lines 252–255) allows arbitrary `prob : ∀ {k : ℕ}, Hist S A k → A → ℝ` with `prob_nonneg` and `prob_sum_one`, with no memory bound. State-history-only subclass `Strategy.IsStateHistoryOnly` (lines 267–268) requires dependence only on `h.states`. | **Exact match.** Soundness universally upper-bounds all of `Strategy`; completeness constructs an explicit state-history-only `sigmaHat`. |
| Priority function $p : S \to \mathbb{N}$; run satisfies $\Omega$ iff the smallest priority occurring infinitely often is even | `InfStates` (line 919), `InfPrios` (line 922), and `ParityEvent prio` (lines 925–926): `{ω | ∃ m ∈ InfPrios prio ω, (∀ m' ∈ InfPrios prio ω, m ≤ m') ∧ Even m}`. `memdpPrio` (lines 1833–1835) maps `.top ↦ 0` and all other states to `1`; `pathMeasure_parity_eq_reach_of_absorbing` (lines 1207–1268) proves exact equality with `ReachEvent .top`. | **Exact match.** Since `S` is finite nonempty, `InfPrios prio ω` is nonempty and has a unique minimum, and `ParityEvent prio` coincides almost surely with the Borel-measurable event `ReachEvent .top`. |
| Exact universal value $V_{\mathrm{uni}} = \sup_\sigma \min_{e \in E} \Pr^\sigma_{P_e, s_0}(\Omega) \ge \lambda$ for rational $\lambda \in [0, 1]$ | `envProb` (lines 1271–1273), `worstCaseProb` (`⨅ e : M.E, envProb ...`, lines 1291–1292), `V_uni` (`⨆ σ : Strategy M.S M.A, worstCaseProb M σ`, lines 1307–1308), `V_uni_stateOnly` (lines 1310–1311). Threshold $\lambda = \frac{1}{2} \in [0, 1] \cap \mathbb{Q}$. | **Exact match.** Because `M.E` is finite nonempty and `envProb ∈ [0, 1]`, `⨅` is the exact finite minimum and `⨆` is the exact bounded supremum over all strategies. |
| Deterministic 2-counter Minsky machine reduction (`draft.md` Theorem 1 & Corollary 1) | `MinskyMachine` (lines 1348–1354), `step`, `run`, `Halts`, `firstHaltTime` (lines 1383–1416); `theorem_1_main_reduction` (lines 6275–6304) proves `¬ M.Halts ↔ (1 / 2 : ℝ) ≤ V_uni (memdpOfMinsky M)` plus exact attainment and explicit halting gap `δ > 0`; `corollary_1_exact_threshold_variants` (lines 6306–6386) proves all four threshold variants. | **Exact match.** Handles all edge cases uniformly, including $T = 0$ (`M.q₀ = M.qHalt`), $d = 0$, self-looping `DEC`, and arbitrary counter values. |

---

## Certified Targets (`targets.json`, exact order)

| # | Declaration (`FrontierRL.MEMDPThreshold506.Certificate`) | Mathematical content verified |
| --- | --- | --- |
| 1 | `checkedValidReductionAndParityEquiv` (`validReductionAndParityEquiv`) | Lemmas 2.1 & 2.2: valid finite rational MEMDP (`|A| = 2`, `|E| = 16`, `s₀ = .start`, `prio .top = 0`, `prio s = 1` for `s ≠ .top`, rational row sums $= 1$), parity-to-reachability equivalence, and start-state $(\frac{1}{9}, \frac{8}{9})$ decomposition. |
| 2 | `checkedCheckTreeInvarianceAndCompensation` (`checkTreeInvarianceAndCompensation`) | Lemmas 3.1 & 3.2: uniform-prior invariance $= \frac{1}{2}$ on the depth-8 check tree for every $\sigma \in \Sigma$, and existence of a state-history-only strategy achieving $\frac{1}{2} - \frac{1}{8} d_e$ for every zero-sum $d \in [-\frac{1}{2}, \frac{1}{2}]^E$. |
| 3 | `checkedRankOneAndDriftNonpos` (`rankOneAndDriftNonpos`) | Lemmas 4.1 & 4.2: unconditional rank-1 factorization $Q_{(i, j)}(h) = \kappa(h) v_i(h) v_j(h)$ on active histories and exact nonpositive drift formulas for `scale`, `check`, and `haltBot`. |
| 4 | `checkedDriftStayAndLoopUnroll` (`driftStayAndLoopUnroll`) | Lemmas 4.3 & 4.4: summability and exact infinite-horizon drift-stay identity, subtree excess nonpositivity and one-step decomposition, and infinite-horizon loop-unrolling inequality with exact $-\frac{1}{32} R_\sigma Q_{e^*} q_\infty$ stay penalty. |
| 5 | `checkedCompletenessNonHalting` (`completenessNonHalting`) | Lemma 5.1 & Proposition 5.1: honest invariant along `honestHist`, zero drift, `P_avg (honestStrat M) (ReachEvent .top) = 1/2`, state-history-only `sigmaHat` attaining $\frac{1}{2}$ in all $16$ environments, and $V_{\mathrm{uni}} = V_{\mathrm{uni}}^{\mathrm{state}} = \frac{1}{2}$ when $\neg M.\mathrm{Halts}$. |
| 6 | `checkedSoundnessHalting` (`soundnessHalting`) | Lemma 6.1, Propositions 6.1 & 6.2: quadratic gap $(2^n - 1)^2 \ge \frac{1}{4}$ ($n \neq 0$), positivity of explicit rational `deltaZero`, uniform-prior upper bound $\frac{1}{2} - \delta_0$ at $q_0$, and universal upper bound $V_{\mathrm{uni}} \le \frac{1}{2} - \delta_0 / 9 < \frac{1}{2}$ when $M.\mathrm{Halts}$. |
| 7 | `checkedMainReductionTheorem` (`mainReductionTheorem`) | Theorem 1: exact biconditional `¬ M.Halts ↔ 1/2 ≤ V_uni (memdpOfMinsky M)` with exact non-halting attainment by a state-history-only strategy and explicit halting gap `δ > 0`. |
| 8 | `checkedExactThresholdVariants` (`exactThresholdVariants`) | Corollary 1: exact biconditional with `¬ M.Halts` for strategy existence, state-history-only `V_uni_stateOnly`, and uniform-prior supremum values at both `start` and `ctrl M.q₀`. |

---

## Remaining Formal Bridge and Honest Scope Notes

1. **Reduction computability and Minsky's theorem (external classical bridge for undecidability):** `Solution.lean` formally proves the exact mathematical many-one equivalence `¬ M.Halts ↔ (1 / 2 : ℝ) ≤ V_uni (memdpOfMinsky M)` (together with all four variants in `exactThresholdVariants`) for every finite 2-counter Minsky machine `M`. It does **not** formalize Turing-machine bit encodings, Mathlib's `ComputablePred`, or Minsky's 1961/1967 undecidability theorem. Because `memdpOfMinsky M` is an explicit finite rational lookup table of size $O(|Q|)$ over `ℚ` (polynomial-time computable from the finite description of $M$), combining `mainReductionTheorem` with Minsky's theorem yields $\Pi_1^0$-hardness and undecidability directly.
2. **$\Pi_1^0$ upper bound (external literature bridge for completeness):** Undecidability ("No" to FRL-506) requires only $\Pi_1^0$-hardness. The sharper classification **$\Pi_1^0$-complete** (Corollary 1(1)) additionally invokes the published quantitative gap algorithms of Chatterjee–Doyen–Raskin–Sankur (ICALP 2025, Theorem 17) or Bordais–Raskin (ICALP 2026, Theorem 15), which make $V_{\mathrm{uni}}(\mathcal{M}) < \lambda$ recursively enumerable ($\Sigma_1^0$).
3. **Minor implementation simplification (`MState M.Q`):** Whereas `draft.md` defines $S_{\mathrm{act}} = Q \sqcup \{q_{\mathrm{L1}}, q_{\mathrm{L2}} : q \in Q_{\mathrm{DEC}}\}$ (size $258 + |Q| + 2|Q_{\mathrm{DEC}}|$), `Solution.lean` defines `loop1 q` and `loop2 q` for all `q : M.Q` (size $258 + 3|Q|$) and routes unreachable loop states deterministically to `.bot`. This preserves finiteness, polynomial size, exact reachability probabilities, and every theorem statement identically.
4. **Expositional polish verified in formalization:** All four non-blocking expositional items noted in the adversarial referee report—explicit 3-way partition in Lemma 4.3, distinct helper `treeProb` in Section 3, total definition of `sigmaHat` on unreachable histories, and separate statements for uniform-prior suprema at both `.start` and `.ctrl M.q₀`—are cleanly implemented in `Solution.lean`.
5. **Independent human peer review and priority confirmation remain pending.**
