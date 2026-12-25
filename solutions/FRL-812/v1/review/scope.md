# Formal-to-Informal Correspondence and Scope Audit · FRL-812

This document records the exact formalization scope, zero-vacuity audit, and clause-by-clause correspondence of `lean/Solution.lean` (`1,902` lines, `94,695` bytes, SHA-256 `d97411ff40871324caee3154a856b05156a735f1e6cd41dcadae99dfe687a11f`) against the frozen specification `questions/FRL-812/v1/question.json` (SHA-256 `8fed68967ba7b2dbfd156e59871bfb443c17e430e21f565f677a562889f3097c`).

*Human technical review is pending; no priority claim is made.*

---

## Independent Replay and Hygiene Verdict

**PASS (byte-for-byte replay parity; hygiene and boundary checks clean; well under 250 KiB asset limit).**

- **Replay API:** Independent invocation of `publication.certificates.compile_file`, `publication.certificates.document`, and `quality.boundary.check_content` on `Solution.lean`.
- **Toolchain & Libraries:** Pinned Lean 4.24.0 (`797c613eb9b6d4ec95db23e3e00af9ac6657f24b`) and Mathlib (`f897ebcf72cd16f89ab4577d0c826cd14afaafc7`, manifest SHA-256 `d1208145605d20579ecc91977126e7647e0216a3f7b7d2b9a55d33d040bcd0b8`), platform `macOS arm64`, binary SHA-256 `9544be237d91099efe1db8cb97d0c359fa13aa94f565e9972bfb8b63abbcb437`.
- **Command:** `lean --trust=0 -M3600 -j2 -DwarningAsError=true Solution.lean` (elapsed `548.2 s`, `exit_code = 0`, `stderr = ""`).
- **Receipt parity:** Replaying `compile_file` + `document` agrees **byte for byte** with the source verification certificate across every field (`source_sha256`, `command`, `date`, `exit_code`, `stdout`, `stderr`, `checks`, `axioms`, and pinned package revisions; `diff_keys = []`).
- **Target ordering note:** All `11` declarations match the `11` `example` / `#print axioms` checks at lines 1881–1902 of `Solution.lean` in exact source order (`theorem1_explicit_harmful_witness` precedes `theorem1_exact_t2_iff` in source order, while `document()` sorts JSON keys canonically).
- **Axioms:** Exclusively `["propext", "Classical.choice", "Quot.sound"]` across all `11` certified declarations.
- **Hygiene & asset bounds:**
  - Zero `set_option` overrides (in particular zero `maxHeartbeats` or linter relaxations).
  - Zero occurrences of disallowed tokens (`sorry`, `admit`, `unsafe`, `axiom`, `partial`, `extern`, `macro`, `run_cmd`, `elab`, `native_decide`, `implemented_by`, `csimp`); `#` appears exclusively in the `11` terminal `#print axioms` directives.
  - Self-contained proof of the finite-dimensional real symmetric spectral theorem (`exists_orth_diag`, lines 398–496) via Rayleigh-quotient compactness on the unit sphere and Householder reflections—zero axiomatized linear-algebra black boxes.
  - `Solution.lean` is `94,695` bytes (`<= 256,000`), passing `quality.boundary.check_content` cleanly with no size exception.

---

## Zero-Vacuity Audit of Core Lean Definitions

Every core predicate and functional in `Solution.lean` (lines 33–73) is quantified over arbitrary finite dimensions `n : ℕ` or `k : ℕ` and arbitrary real matrices/vectors (no fixed toy dimension `d = 2, 3` and no degenerate hypotheses):

- `IsOrthProj {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) : Prop := Pᵀ = P ∧ P * P = P` — exact orthogonal projector on $\mathbb{R}^n$.
- `IsPSD {n : ℕ} (A) : Prop := Aᵀ = A ∧ ∀ x : Fin n → ℝ, 0 ≤ dotProduct x (A *ᵥ x)` and `LoewnerLE A B := IsPSD (B - A)` — exact symmetric PSD cone and Loewner order $A \preceq B$.
- `IsUnitVec {n : ℕ} (u) : Prop := dotProduct u u = 1` and `rankOneProj u := Matrix.vecMulVec u u` — exact unit vectors and rank-1 projectors $u u^\top$.
- `fQuad (x : ℝ) : ℝ := x * (1 - x)` — exact per-mode forgetting function $f(\lambda) = \lambda(1 - \lambda) = \frac{1}{4}\sin^2(2\theta)$.
- `deltaF2 A₀ PiU` and `deltaF2Rank1 A₀ u` — exact $T = 2$ isotropic forgetting change functionals, proved equal to the raw projector trace difference `(Pi₁ * P₂_tilde * P₁ * P₂_tilde).trace - (Pi₁ * P₂ * P₁ * P₂).trace` directly from arbitrary orthogonal projections `P₁, P₂, PiU` with `P₂ * PiU = PiU` in `prop1_2_master_replay_identity` (no diagonalization assumed).
- `deltaFT C D PiU` and `deltaFTRank1 C D u` — exact multi-task ($T \ge 2$) forgetting change functionals, proved equal to `(P_t_tilde * G * P_t_tilde * Sig).trace - (P_t * G * P_t * Sig).trace` for arbitrary matrices `G, Sig` and orthogonal projections `P_t, PiU` with `P_t * PiU = PiU` in `theorem5_multitask_master_formula`.

All quantifiers are inhabited and non-vacuous: `theorem1_explicit_harmful_witness` explicitly constructs a unit vector `u` with strictly positive forgetting increase `0 < deltaF2Rank1 A₀ u` whenever `π / 4 < θ j - θ i`; `theorem2_globally_optimal_coreset` explicitly constructs `Pi_star` satisfying `IsOrthProj Pi_star`, `Pi_star.trace = I_star.card`, `deltaF2 A₀ Pi_star ≤ 0`, and global optimality over all rank-`m` orthogonal projections; and `theorem5_spectral_decomposition` explicitly constructs an orthonormal eigenbasis `{u a | a ∈ J}` with `J.card = PiU.trace` and `PiU = ∑ a ∈ J, rankOneProj (u a)`.

---

## Clause-by-Clause Correspondence Against `question.json`

| Frozen clause (`question.json`) | Coverage in `Solution.lean` & `manuscript.md` | Audit verdict |
| --- | --- | --- |
| Sequential minimum-norm interpolation with null-space projectors $P_t = I - \Pi_t$, replay update $\tilde{P}_t = P_t - \Pi_U$, and isotropic expected forgetting ($T = 2$ and general $T \ge 2$) | **Lean-certified:** `prop1_2_master_replay_identity` (lines 500–596) proves the exact $T = 2$ trace identity directly from arbitrary orthogonal projections `P₁, P₂, PiU` with `P₂ * PiU = PiU`, and `prop1_2_rank1_variance_identity` (lines 599–642) proves the rank-1 variance–forgetting identity. `theorem5_multitask_master_formula` (lines 646–698) proves the exact $T \ge 2$ identity for arbitrary `P_t, PiU, G, Sig` (covering both average-case $F_{S'}$ and empirical $F_S$). **Manuscript:** Lemma 1.1 proves the Halmos CS decomposition reducing `P₂ P₁ P₂` to `A₀` on $H = P_2(V_1)$ with $M_{11}$ invariance. | **Core identities Lean-certified; Halmos CS reduction in manuscript.** |
| Necessary and sufficient spectral conditions for $T = 2$ when $\|P_2 P_1\|_{\mathrm{op}} > \frac{\sqrt{2}}{2}$ (exceeding Mahdaviyeh et al.'s Proposition 3.6) | **Lean-certified:** `theorem1_exact_t2_iff` (lines 1164–1294) proves the 4-way equivalence on arbitrary `k : ℕ`, `θ : Fin k → ℝ` in `[0, π/2]`, and orthogonal `Q` with `A₀ = Q * diag(cos² θ) * Qᵀ`: all-rank benignness (`∀ PiU, IsOrthProj PiU → deltaF2 A₀ PiU ≤ 0`) $\iff$ rank-1 benignness $\iff$ active principal-angle spread `∀ i j, θ j - θ i ≤ π/4` $\iff$ pairwise algebraic criterion. `theorem1_explicit_harmful_witness` (lines 1110–1161) constructs the explicit rank-1 harmful witness whenever `π/4 < θ j - θ i`. **Manuscript:** Theorem 1(1)–(2) adds the exact rank-$m$ worst-case maximum via Cauchy interlacing; Corollary 1.3 diagnoses all 3 gaps of Prop. 3.6; Theorems 3A, 3B, 4A–4C characterize pointwise, $F_{\max}$, Haar, and Gaussian random replay. | **Sharp $T = 2$ IFF & harmful witness Lean-certified; extensions in manuscript.** |
| Minimax-optimal forgetting frontier and small-buffer ($m < d$) coreset rules at $T = 2$ | **Lean-certified:** `theorem2_globally_optimal_coreset` (lines 1396–1575) proves for every `k : ℕ`, every spectrum `lam : Fin k → [0, 1]`, and every top-`m` subset `I_star` maximizing `fQuad (lam i)` that `Pi_star` is a rank-`m` orthogonal projection achieving `deltaF2 A₀ Pi_star = -∑ i ∈ I_star, fQuad (lam i) ≤ 0`, globally minimizes `deltaF2 A₀ PiU` over **all** rank-`m` orthogonal projections `PiU` (via Ky Fan trace dominance), and satisfies pointwise $w^\star$-benignness `yᵀ (1 - Pi_star)(1 - A₀)(1 - Pi_star) y ≤ yᵀ (1 - A₀) y` for all `y`. | **Exact match, Lean-certified.** |
| Multi-task ($T \ge 3$) necessary/sufficient spectral conditions and whether pairwise principal-angle bounds generalize | **Lean-certified:** `theorem5_multitask_master_formula`, `theorem5_spectral_decomposition` (lines 740–891), and `theorem5_universal_rank1_reduction` (lines 894–914) prove that for **all** $T \ge 2$ and arbitrary symmetric `C, D`, $\Delta_t \bar{F}_T(\Pi_U)$ decomposes additively over an orthonormal eigenbasis of $\Pi_U C \Pi_U$, reducing all-rank benignness equivalently to rank-1 benignness. **Manuscript (Round-2 referee-verified):** Theorem 6 proves the sharp $d \ge T + 1$ impossibility of any pairwise overlap threshold $\max_{s<t}\|P_s P_t\|_{\mathrm{op}} \le \varepsilon$ (chained rank-1 null-space family with $\Delta_T \bar{F}_T = \frac{\varepsilon^{2T+2}}{4(T-1)^2}(1 + \sqrt{2}\varepsilon + O(\varepsilon^2)) > 0$, plus block-Gershgorin sharpness proving $d \le T$ is impossible); Theorem 7 proves the necessary anticommutator condition $C_t D_t + D_t C_t \succeq 0$, Loewner sufficient condition, and exact commuting IFF. | **Multi-task master identity & universal rank-1 reduction Lean-certified; $d \ge T+1$ impossibility & Theorem 7 in manuscript.** |
| Online sample-selection rule $R_m$ ($m < d$) guaranteed never to increase expected forgetting across $T \ge 2$ | **Lean-certified:** `theorem8_2_commuting_proj_loewner` (lines 1580–1606), `theorem8_2_eigenvector_loewner` (lines 1609–1635), and `theorem8_2_loewner_trace_monotonicity` (lines 1638–1694) certify the complete operator engine of causal online Algorithm B: for any PSD `D` and unit eigenvector `u` (or commuting orthogonal projection `PiU`), `(1 - PiU) * D * (1 - PiU) ⪯ D`, Loewner congruence `A ⪯ B → Pᵀ A P ⪯ Pᵀ B P`, and PSD trace monotonicity `M ⪰ 0 ∧ A ⪯ B → tr(M A) ≤ tr(M B)`. **Manuscript:** Theorem 8(1)–(3) assembles the multi-step induction $\tilde{\Sigma}_t \preceq \Sigma_t$ for causal online Algorithm B (any future task sequence, any PSD $\bar{M}_{<T}$) and the offline pointwise Algorithm A (under $\ker(\bar{M}_{<T}) \supseteq M_{\le T}$). | **Loewner dominance, congruence & trace monotonicity Lean-certified; multi-step online wrapper & Algorithm A in manuscript.** |
| Respects `boundary` (no $m \ge d$ full-rank recovery, no $O(d^2)$ null-space projector storage, no isotropic-Gaussian-task-only specialization, goes beyond sufficient-only $\|P_2 P_1\|_{\mathrm{op}} \le \frac{\sqrt{2}}{2}$) | Every result holds for arbitrary $m < d$ (including $m = 1$), arbitrary task subspace geometries (without isotropic-task assumptions), condensed small-buffer replay subspaces $U \subseteq H_t$ of rank $m_t$, and gives exact IFFs strictly sharpening $\|P_2 P_1\|_{\mathrm{op}} \le \frac{\sqrt{2}}{2}$. | **Exact match.** |

---

## Certified Declarations (`lean/Solution.lean`, Exact Source Order)

| # | Lean Declaration (`H19_04.*`) | Target Spec (`H19_04.*`) | Lines | Mathematical Content Verified |
| --- | --- | --- | --- | --- |
| 1 | `prop1_2_master_replay_identity` | `Prop1_2_MasterReplayIdentity` | 500–596 | Proposition 1.2(2): Exact $T = 2$ trace identity $\mathrm{tr}(\Pi_1 \tilde{P}_2 P_1 \tilde{P}_2) - \mathrm{tr}(\Pi_1 P_2 P_1 P_2) = \Delta \bar{F}(U)$ for arbitrary orthogonal projections $P_1, P_2, \Pi_U$ with $P_2 \Pi_U = \Pi_U$. |
| 2 | `prop1_2_rank1_variance_identity` | `Prop1_2_Rank1VarianceIdentity` | 599–642 | Proposition 1.2(3): Rank-1 reduction `deltaF2 A₀ (u uᵀ) = deltaF2Rank1 A₀ u` and variance–forgetting identity $\Delta \bar{F}(u) = \mathrm{Var}_u(\Lambda) - \mathbb{E}_u[\Lambda(1 - \Lambda)]$. |
| 3 | `theorem1_explicit_harmful_witness` | `Theorem1_ExplicitHarmfulWitness` | 1110–1161 | Theorem 1 (necessity witness): Whenever $\theta_j - \theta_i > \frac{\pi}{4}$, constructs explicit unit vector $u$ with $\Delta \bar{F}(u) = \frac{1}{4} - f(\lambda_i) - f(\lambda_j) > 0$. |
| 4 | `theorem1_exact_t2_iff` | `Theorem1_ExactT2IFF` | 1164–1294 | Theorem 1(3) (main $T = 2$ IFF): 4-way equivalence between all-rank benignness, rank-1 benignness, active principal-angle spread $\theta_j - \theta_i \le \frac{\pi}{4}$, and pairwise algebraic eigenvalue condition. |
| 5 | `theorem2_globally_optimal_coreset` | `Theorem2_GloballyOptimalCoreset` | 1396–1575 | Theorem 2: Top-$m$ spectral coreset `Pi_star` maximizing $f(\lambda_i)$ is rank-$m$ orthogonal projection, achieves $-\sum_{i \in I^\star} f(\lambda_i) \le 0$, globally minimizes `deltaF2` over all rank-$m$ orthogonal projections, and is pointwise $w^\star$-benign. |
| 6 | `theorem5_multitask_master_formula` | `Theorem5_MultitaskMasterFormula` | 646–698 | Theorem 5(1): Exact multi-task ($T \ge 2$) master formula $\mathrm{tr}(\tilde{P}_t G \tilde{P}_t \Sigma) - \mathrm{tr}(P_t G P_t \Sigma) = \Delta_t \bar{F}_T(U)$. |
| 7 | `theorem5_spectral_decomposition` | `Theorem5_SpectralDecomposition` | 740–891 | Theorem 5(2): Constructs orthonormal eigenbasis $\{u_a\}_{a \in J}$ of $\Pi_U C \Pi_U$ on $U$ with $|J| = \mathrm{tr}(\Pi_U)$ and proves $\Delta_t \bar{F}_T(\Pi_U) = \sum_{a \in J} \Delta_t \bar{F}_T(u_a)$. |
| 8 | `theorem5_universal_rank1_reduction` | `Theorem5_UniversalRank1Reduction` | 894–914 | Theorem 5(3): Universal rank-1 reduction for all $T \ge 2$: all-rank benignness $\iff$ rank-1 benignness for arbitrary symmetric $C, D$. |
| 9 | `theorem8_2_commuting_proj_loewner` | `Theorem8_2_CommutingProjLoewner` | 1580–1606 | Theorem 8(2): Commuting orthogonal projection Loewner dominance $(I - \Pi_U) D (I - \Pi_U) \preceq D$ for any PSD $D$. |
| 10 | `theorem8_2_eigenvector_loewner` | `Theorem8_2_EigenvectorLoewner` | 1609–1635 | Theorem 8(2): Unit eigenvector rank-1 projector commutes with PSD $D$ and satisfies $(I - u u^\top) D (I - u u^\top) \preceq D$. |
| 11 | `theorem8_2_loewner_trace_monotonicity` | `Theorem8_2_LoewnerTraceMonotonicity` | 1638–1694 | Theorem 8(2): Loewner congruence $A \preceq B \implies P^\top A P \preceq P^\top B P$ and PSD trace monotonicity $M \succeq 0, A \preceq B \implies \mathrm{tr}(M A) \le \mathrm{tr}(M B)$. |

---

## Honest Scope Boundaries and Formalization Notes

1. **Exact Lean vs. manuscript boundary:** `lean/Solution.lean` certifies the 11 core algebraic, spectral, coreset, multi-task rank-1 reduction, and Loewner dominance theorems listed above (covering Proposition 1.2, Theorem 1(3) + witness, Theorem 2, Theorem 5, and the operator core of Theorem 8(2)). The remaining results in `manuscript.md`—namely Lemma 1.1 (Halmos CS decomposition reducing raw $(P_1, P_2)$ to the active diagonalized block `A₀`), Theorem 1(1)–(2) (exact rank-$m$ maximum formula via Cauchy interlacing), Theorems 3A & 3B (pointwise and $F_{\max}$ IFFs), Theorems 4A–4C (Haar and Gaussian Beta–Sherman–Morrison random-replay laws), Theorem 6 (sharp $d \ge T + 1$ impossibility of pairwise principal-angle thresholds for $T \ge 3$), Theorem 7 (necessary anticommutator, Loewner sufficient condition, and commuting IFF), and the multi-step induction wrapper of Theorem 8—are proved analytically in `manuscript.md` and independently checked numerically/symbolically, but are not separately formalized in `Solution.lean`.
2. **Condensed linear-combination replay vs. raw-row subset selection:** As noted in `manuscript.md` (Theorem 2 Remark and Section 6.4), realizing an arbitrary spectral coreset subspace $R^\star \subseteq \sum_{s=1}^{t-1} V_s$ from finite training sets $(X_s, y_s)$ uses condensed linear combinations $r = \sum_s X_s^\top c_s$ with labels $y_r = \sum_s c_s^\top y_s$ (requiring no oracle access to $w^\star$ by linearity), rather than restricting to raw rows of $X_s$.
3. **Namespace preservation:** `Solution.lean` preserves its certified Lean namespace `H19_04` byte-for-byte (`d97411ff40871324caee3154a856b05156a735f1e6cd41dcadae99dfe687a11f`) without post-certification edits.
4. **External review status:** Human technical review is pending; no priority claim is made.
