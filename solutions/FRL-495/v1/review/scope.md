# Lean 4 Correspondence and Replay Scope Review — FRL-495 v1

**Audit verdict:** **PASS — Exact correspondence confirmed; independent read-only replay succeeded with byte-for-byte receipt match.**

This review audits [Solution.lean](../Solution.lean) (5,388 lines, 289,363 bytes) line-by-line against the frozen specification in [question.json](../../../../questions/FRL-495/v1/question.json) (archived SHA-256 `62eff868ca7349882dd0f5c4ea087b9b8a35442f58f67d69dd4e67638e667c81`) and verifies [verification.json](../verification.json) by independent read-only execution of `publication.certificates.compile_file`.

---

## 1. Independent Replay and Hygiene Audit

- **Archived question digest (`question.json`):** `62eff868ca7349882dd0f5c4ea087b9b8a35442f58f67d69dd4e67638e667c81` (matches `FRONTIERRL_ENGINEERING_HANDOFF.md`).
- **Formal source digest (`Solution.lean`):** `1058dc1b9f50e5bf0300fdac6f8dcbc6d979600ae4e5eb30779d35609e6df35a` (matches `verification.json` byte-for-byte).
- **Independent replay:** Re-executed `publication.certificates.compile_file` in read-only memory (without touching `Solution.lean`, `targets.json`, or `verification.json`) under pinned Lean `4.24.0` (githash `797c613eb9b6d4ec95db23e3e00af9ac6657f24b`), Mathlib `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`, and flags `--trust=0 -M3600 -j2 -DwarningAsError=true`.
  - Exit code: `0` (wall time ~37 s), empty `stderr`, zero warnings.
  - Replay record equality against saved `verification.json`: **exact match (`True`)** across every key (`command`, `source_sha256`, `lean`, `binary_sha256_on_review_host`, `platform`, `mathlib`, `mathlib_manifest_sha256`, `package_revisions`, `date`, `exit_code`, `stdout`, `stderr`, `checks`, `axioms`).
- **Options and imports:** `set_option autoImplicit false` (line 14). Only twelve standard Mathlib modules are imported (`Mathlib.Analysis.SpecialFunctions.Log.Basic`, `ExpDeriv`, `Convex.SpecificFunctions.Basic`, `Data.Nat.Log`, `Data.Fintype.Pi`, `Algebra.BigOperators.Fin`, `Order.ConditionallyCompleteLattice.Basic`, and standard tactics `FieldSimp`, `Linarith`, `NormNum`, `Positivity`, `Ring`). Zero untrusted imports.
- **Forbidden-token scan:** Zero occurrences of `sorry`, `admit`, `axiom` declarations (the sole string match at line 5367 is the comment `-- Public target comparisons and axiom reports.`), `unsafe`, `partial`, `native_decide`, `implemented_by`, `extern`, `csimp`, or custom `local instance` overrides.
- **Axioms:** All 10 terminal declarations depend exclusively on `[propext, Classical.choice, Quot.sound]`.

---

## 2. Line-by-Line Correspondence with the Frozen Question

### 2.1 Parameters and Rate Functional
- `Psi` ([Solution.lean#L23-L26](../Solution.lean#L23-L26)) defines $\Psi(N, H, B, \mu) = \min\!\bigl(H,\ \min(HB/N,\ \mu H \ln B / (N \ln(\mu+1)))\bigr)$, and `MRate` ([Solution.lean#L4962-L4963](../Solution.lean#L4962-L4963)) defines $M(H, B, \mu) = H \min(B,\ \mu \ln B / \ln(\mu+1))$.
- All terminal minimax statements enforce exact integer hypotheses `1 ≤ N`, `1 ≤ H`, `2 ≤ B`, and real `1 ≤ μ`, `μ ≤ (H : ℝ)`, matching the frozen domain $N, H \ge 1$, $B \ge 2$, $\mu \in [1, H]$.

### 2.2 Finite $H$-Step Stationary MDP and One-Sided Recoverability
- `FinDist` ([Solution.lean#L28-L31](../Solution.lean#L28-L31)) enforces nonnegative weights summing to `1` over a finite type (`FinDist.nonempty` ensures nonemptiness).
- `FiniteMDP` ([Solution.lean#L73-L78](../Solution.lean#L73-L78)) encodes fixed initial law `P0 : FinDist S`, stationary transition kernel `P : S → A → FinDist S`, and deterministic stationary rewards `r : S → A → ℝ` in `[0, 1]`.
- `VExpert` and `QExpert` ([Solution.lean#L81-L88](../Solution.lean#L81-L88)) are indexed by remaining steps $k \in \{0, \dots, H\}$ with base `VExpert M πE 0 s = 0` and recursion `VExpert M πE (k + 1) s = QExpert M πE k s (πE s)`. `JDet_eq_init_VExpert` proves $J(\pi) = \sum_s P_0(s) V_H^\pi(s)$.
- `Recoverable` ([Solution.lean#L117-L120](../Solution.lean#L117-L120)) imposes
  $$
  \forall (h : \mathrm{Fin}\,H)\ (s : S)\ (a : A),\quad V^E_{H - h}(s) - Q^E_{H - h - 1}(s, a) \le \mu.
  $$
  Zero off-by-one shift: at $h = 0$ (step 1 of $H$), remaining horizon is $H$ and post-action remaining horizon is $H - 1$; at $h = H - 1$ (final step), remaining horizon is $1$ and post-action remaining horizon is $0$, reducing to $r(s, \pi^E(s)) - r(s, a) \le \mu$. Crucially, `Recoverable` is **strictly one-sided** and does **not** assume $V_h^E \ge Q_h^E$ (non-optimal experts are fully covered by all upper bounds).

### 2.3 Policy Class, Output Policies, and One-Label-Per-Rollout Protocol
- `MarkovPolicy` ([Solution.lean#L123-L124](../Solution.lean#L123-L124)) represents arbitrary randomized time-dependent Markov policies $\pi_h(a \mid s)$; `DeployPolicy` ([Solution.lean#L337-L340](../Solution.lean#L337-L340)) represents arbitrary finite episode-start mixtures of `MarkovPolicy`s with expected return `JDeploy` ([Solution.lean#L342-L344](../Solution.lean#L342-L344)).
- `HistoryPolicy` ([Solution.lean#L914-L915](../Solution.lean#L914-L915)) takes any within-episode state-action prefix `EpisodePrefix S A h := (Fin h → S × A) × S` to `FinDist A`; `rolloutProb` ([Solution.lean#L925-L930](../Solution.lean#L925-L930)) defines the exact $H$-step rollout probability (proved nonnegative and summing to `1`).
- `BehavLearner` ([Solution.lean#L1189-L1192](../Solution.lean#L1189-L1192)) maps past transcripts `Transcript S A H t` (containing only rollouts, queried time indices, and noiseless expert actions—**no rewards**) to a `HistoryPolicy`, maps past transcript plus completed rollout `z` to a randomized single queried time index `FinDist (Fin H)`, and maps the final $N$-round transcript to a `DeployPolicy`. `ProtocolLearner` ([Solution.lean#L1194-L1197](../Solution.lean#L1194-L1197)) further allows arbitrary finite-support correlated cross-round training randomness (`seedDist`).
- `roundProb` and `transcriptProb` ([Solution.lean#L1209-L1226](../Solution.lean#L1209-L1226)) implement conditionally independent fresh $H$-step rollouts, single post-rollout time query, and noiseless expert label $y_t = \pi^E(s_{t, h_t})$ with zero extra unlabeled rollouts or offline data.
- `AdmissibleInstance` ([Solution.lean#L1483-L1491](../Solution.lean#L1483-L1491)) enforces `ℬ : Finset (Fin nS → Fin nA)` with exact cardinality `ℬ.card = B`, `πE ∈ ℬ`, and `Recoverable M H πE μ`.
- `GlobalLearner`, `worstCaseRisk`, and `minimaxRisk` ([Solution.lean#L1493-L1503](../Solution.lean#L1493-L1503)) faithfully capture $\inf_{\mathrm{Alg}} \sup_{M, \mathcal{B}, \pi^E} \mathbb{E}[J(\pi^E) - J(\widehat\pi_{\mathrm{Alg}})]$ with $(N, H, B, \mu, S, A, \mathcal{B})$ supplied to the learner before round 1. Nonemptiness and boundedness (`worstCaseRisk_nonempty`, `worstCaseRisk_bddAbove`, `BddBelow` in `minimax_rate`) are explicitly proved so neither `sSup` nor `sInf` can default to `0` vacuously.
- **No information leakage in `alg1Behav`:** In `checkedAlg1`, the argument `⟨πE, hMem⟩` has type `ℬ.Nonempty : Prop`; by proof irrelevance in Lean, `pickPolicy` depends solely on `ℬ` and `V`, and `combinedLearner` ([Solution.lean#L2639-L2650](../Solution.lean#L2639-L2650)) constructs `hℬ : ℬ.Nonempty` purely from `ℬ.card = B` and `2 ≤ B`, without any reference to `πE`, `M`, or `r`.

---

## 3. Audit of All Ten Terminal Certificates

Namespace: `FrontierRL.Imitation495.Certificate` ([Solution.lean#L5251-L5388](../Solution.lean#L5251-L5388)).

| Terminal Declaration | Target Prop | Verified Content & Proof Audit |
|---|---|---|
| `checkedStoppingPDL` | `stoppingPDL` | **Lemma 1** (`stopping_pdl_bound`, L751): Stopping-time performance-difference bound for arbitrary `[Fintype S] [Fintype A]`, arbitrary stopping times $\sigma$, and one-sided recoverability $V_h^E - Q_h^E \le \mu$ (without assuming optimality of $\pi^E$). |
| `checkedAlg1` | `alg1Bound` | **Proposition 1** (`prop1_alg1_bound`, L1758): Algorithm 1 (first-disagreement version-space elimination) achieves $\le \min(H, H(B-1)/N)$ for arbitrary `[Fintype S] [Fintype A]`. |
| `checkedAlg2` | `alg2Bound` | **Proposition 2** (`prop2_alg2_bound`, L2029): Algorithm 2 (majority vote + uniform time query) achieves $\le \min(H, \mu H \lfloor \log_2 B \rfloor / N)$ for arbitrary `[Fintype S] [Fintype A] [Nonempty A]`. |
| `checkedAlg3` | `alg3Bound` | **Proposition 3** (`prop3_alg3_bound`, L2378): Algorithm 3 (thresholded stopping-time / uniform coin-flip query, $\mu \ge e$) achieves $\le \min(H, \frac{2e-1}{e-1}\frac{\mu H \ln B}{N \ln \mu})$ for arbitrary `[Fintype S] [Fintype A] [Nonempty A]`. |
| `checkedUpper` | `upperBound` | **Combined Upper Bound** (`upper_bound_combined`, L2652): Explicit `combinedLearner` achieves $\le 4\Psi(N, H, B, \mu)$ uniformly over all `AdmissibleInstance H B μ` for all $N, H \ge 1, B \ge 2, \mu \ge 1$. |
| `checkedConstructionI` | `constructionI` | **Proposition 4** (`prop4_constructionI`, L4842): Construction I ($K$ disjoint length-$L$ needle cycles with $4 \le L \le \mu \le H$, $K \ge 1$, $L^K \le B$, exact class cardinality $B$) forces gap $\ge \min(H/32, K L H / (160 N))$ against every `GlobalLearner N H B`. Uses exact Bellman optimality (`c1Cycle_bellman_opt`), cycle mass conservation (`c1_cycle_mass_eq`), and coordinate-update null-expert coupling (`c1_coord_lower`). |
| `checkedConstructionII` | `constructionII` | **Proposition 5** (`prop5_constructionII`, L3355): Construction II ($K = \lfloor \log_2 B \rfloor$ disjoint absorbing states, exact class cardinality $B$) forces gap $\ge \min(H/4, H \lfloor \log_2 B \rfloor / (8 N))$ against every `GlobalLearner N H B` for all $N, H \ge 1, B \ge 2, \mu \ge 1$. |
| `checkedLower` | `universalLower` | **Universal Lower Bound** (`lower_bound_universal`, L5159): Exhaustive four-case synthesis (Cases A–D) yields an admissible instance with gap $\ge \frac{1}{427}\Psi(N, H, B, \mu)$ against every `GlobalLearner N H B` for all $N, H \ge 1, B \ge 2, \mu \in [1, H]$. |
| `checkedMinimaxRate` | `minimaxRate` | **Theorem 1** (`minimax_rate`, L5196): $\frac{1}{427}\Psi(N, H, B, \mu) \le \mathrm{minimaxRisk}(N, H, B, \mu) \le 4\Psi(N, H, B, \mu)$ jointly for all $N, H \ge 1, B \ge 2, \mu \in [1, H]$. |
| `checkedSampleComplexity` | `sampleComplexity` | **Sample-Complexity Corollary** (`sample_complexity_bounds`, L5220): For all $N, H \ge 1, B \ge 2, \mu \in [1, H], \varepsilon \in (0, H/427]$, $N < \frac{1}{427} M(H, B, \mu) / \varepsilon \implies \mathrm{minimaxRisk} > \varepsilon$ and $N \ge 4 M(H, B, \mu) / \varepsilon \implies \mathrm{minimaxRisk} \le \varepsilon$ (endpoint-tight at $\varepsilon = H/427$ via `minimax_strong_floor` with saturation floor $H/32$). |

---

## 4. Explicit Remaining Bridges Outside Lean

Three minor, mathematically standard bridges remain outside the Lean file and are recorded transparently:

1. **Canonical finite indexing (`Fin nS`, `Fin nA`):** `AdmissibleInstance`, `GlobalLearner`, `worstCaseRisk`, and `minimaxRisk` range over canonical finite types `Fin nS` and `Fin nA` so the risk supremum/infimum sits in universe `Type 0` (`Set ℝ`). Every finite pair $(S, A)$ is in bijection with $(\mathrm{Fin}\,|S|, \mathrm{Fin}\,|A|)$, and all MDP values and protocol probabilities are relabeling-invariant; moreover, `checkedStoppingPDL` and `checkedAlg1`–`checkedAlg3` are proved directly for arbitrary `(S A : Type) [Fintype S] [Fintype A]`.
2. **Finite-support mixing vs. general measurable probability spaces:** `ProtocolLearner` mixes over finite seed spaces (`FinDist (Fin nSeed)`) of `BehavLearner`s, and `DeployPolicy` mixes over finite collections (`FinDist (Fin nMix)`) of randomized time-dependent `MarkovPolicy`s. Extending the lower bounds to arbitrary measurable probability spaces of randomized training algorithms and arbitrary measurable (e.g., continuous) episode-start mixtures of `MarkovPolicy`s is immediate by linearity of expectation and Fubini's theorem: `prop4_constructionI` and `prop5_constructionII` establish the uniform prior-average lower bound pointwise for every individual `BehavLearner` (so averaging over any probability measure on `BehavLearner` preserves the exact bound), and the deployment bounds (`c1CycleWeight_sum_le`, `c2Weight_sum`, `c1CycleWeight_le_expert`) hold pointwise for every `MarkovPolicy` and integrate linearly over any probability measure on the compact simplex-product space of `MarkovPolicy`s.
3. **Padding witness and written discussion:** In Constructions I and II, Lean pads the core policy class of size $B_0 \le B$ to exact cardinality $B$ using $B - B_0$ unreachable absorbing dummy states (one indicator policy per dummy state) instead of $\lceil \log_2(B - B_0 + 1)\rceil$ binary-encoded dummy states as in the prose manuscript. Both yield finite MDPs with identical reachable dynamics, exact cardinality $|\mathcal{B}| = B$, and zero reward/value on all dummy states. The decoy-state counterexample to greedy querying and the state-only reward remark in `manuscript.md` and `exercise.md` are written exposition outside the formal certificate.
