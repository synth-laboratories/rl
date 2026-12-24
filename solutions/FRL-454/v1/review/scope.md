# Formal Correspondence and Scope Review — FRL-454 v1

The [archived question](../../../../questions/FRL-454/v1/) asks whether, for every admissible finite Markov reward process and every dimension $1 \le d \le n - 1$, the continuous-time exact-LSTD feature ODE starting from Lebesgue-almost-every full-column-rank $\Phi(0) \in \mathbb{R}^{n \times d}$ exists for all $t \ge 0$, retains full column rank, and converges in orthogonal-projector operator norm to the leading $d$-dimensional right eigenspace $U$ of $P$. Exhibiting one admissible model together with a strictly positive-Lebesgue-measure open set of full-column-rank initializations on which global rank-preserving solutions exist and fail to converge to $\Pi_U$ refutes the universal statement.

---

## 1. Line-by-Line Correspondence with `question.json`

Every definition and hypothesis in [`Solution.lean`](../Solution.lean) (3,277 lines, 162,516 bytes) was audited against the frozen specification in `FrontierRL-public/questions/FRL-454/v1/question.json` (SHA-256 `4b1fe0ca71eb62c4b3e2666d370fc9466e40efff55224f5ed777a6f743fa4c20`):

| Frozen Requirement (`question.json`) | Formalization in `Solution.lean` | Audit Verdict |
|---|---|---|
| $n$ states, $1 \le d \le n - 1$ | `Fin 3`, `Fin 2` ($n = 3$, $d = 2$) | **Exact match** |
| Row-stochastic $P$ ($P_{ij} \ge 0$, $\sum_j P_{ij} = 1$) | `P_mat` ([L38–L41](../Solution.lean#L38-L41)); `P_nonneg`, `P_row_sum` ([L182–L191](../Solution.lean#L182-L191)) | **Exact match** |
| Discount $\gamma \in (0, 1)$, $\Xi = I_n / n$, $G = I_n$, $L = I_n - \gamma P$ | `gamma := 4 / 5`, `Xi_mat := (1/3 : ℝ) • 1`, `G_mat := 1`, `L_mat := 1 - gamma • P_mat` ([L36–L47](../Solution.lean#L36-L47)); `gamma_mem_Ioo` ([L193–L194](../Solution.lean#L193-L194)) | **Exact match** |
| Real diagonalizability with $\lambda_1 \ge \cdots \ge \lambda_n$ and strict gap $\lambda_d > \lambda_{d+1}$ | `V_eig`, `eigVals := ![1, 19/20, 0]` ([L49–L54](../Solution.lean#L49-L54)); `V_eig_det_ne_zero` ($\det = -19 \ne 0$), `P_diag` ($P V_{\mathrm{eig}} = V_{\mathrm{eig}} \operatorname{diag}(1, 19/20, 0)$), `spectral_gap` ($1 > 19/20 > 0$) ([L200–L211](../Solution.lean#L200-L211)). All eigenvalues are nonnegative, so algebraic and modulus orderings coincide. | **Exact match** |
| Assumption 1: $\Phi^T \Xi L \Phi$ invertible for every full-column-rank $\Phi \in \mathbb{R}^{n \times d}$ | `FullColRank Φ := LinearIndependent ℝ (fun j : Fin 2 => fun i : Fin 3 => Φ i j)` ([L70–L71](../Solution.lean#L70-L71)); `L_quad_sos` and `L_quad_pos` ([L213–L239](../Solution.lean#L213-L239)) prove $z^T L z > 0$ for all $z \ne 0$; `assumption1_holds` ([L368–L376](../Solution.lean#L368-L376)) proves `IsUnit (Φᵀ * Xi_mat * L_mat * Φ).det` for all `FullColRank Φ`. | **Exact match** |
| Exact LSTD head $W(\Phi) = (\Phi^T \Xi L \Phi)^{-1} \Phi^T \Xi$ | `tdHead Φ := (Φᵀ * Xi_mat * L_mat * Φ)⁻¹ * Φᵀ * Xi_mat` ([L73–L74](../Solution.lean#L73-L74)) | **Exact match** |
| Continuous-time ODE $\dot{\Phi} = -2\Xi(L\Phi W(\Phi) - I_n)W(\Phi)^T$ | `tdRHS Φ := (-2 : ℝ) • (Xi_mat * (L_mat * Φ * tdHead Φ - 1) * (tdHead Φ)ᵀ)` ([L76–L77](../Solution.lean#L76-L77)); entrywise / Fréchet derivative `HasDerivAt (fun s i j => Φ s i j) (fun i j => tdRHS (Φ t) i j) t` ([L866–L868](../Solution.lean#L866-L868)) | **Exact match** (see Section 3 for the $t = 0$ two-sided vs. right-derivative note) |
| Leading subspace $U = \operatorname{span}(v_1, v_2)$ and Euclidean orthogonal projectors $\Pi_U, \Pi_{\operatorname{col}(\Phi)}$ | `Pi_U` proved symmetric, idempotent, fixing $v_1, v_2$, annihilating $u_U \ne 0$, with `LinearMap.range Pi_U.mulVecLin = Submodule.span ℝ {v1, v2}` ([L419–L482](../Solution.lean#L419-L482)). `orthProj Φ := Φ * (Φᵀ * Φ)⁻¹ * Φᵀ` proved symmetric, idempotent, `orthProj Φ * Φ = Φ`, and `1 - vecMulVec (unitNormal Φ) (unitNormal Φ)` ([L692–L782](../Solution.lean#L692-L782)). | **Exact match** |
| Euclidean operator norm $\|\Pi_{\operatorname{col}(\Phi(t))} - \Pi_U\|_{\mathrm{op}}$ | Stock Mathlib `ContinuousLinearMap` operator norm `‖(Matrix.toEuclideanLin (orthProj (Φ t) - Pi_U)).toContinuousLinearMap‖` on `EuclideanSpace ℝ (Fin 3)` ([L172–L174](../Solution.lean#L172-L174), [L535–L653](../Solution.lean#L535-L653)) | **Exact match** |
| Failure on a positive-Lebesgue-measure set of full-column-rank starts | `badOpenSet` proved open, subset of `FullColRank`, nonempty (contains orthonormal `Phi_star`), with `0 < MeasureTheory.volume (Matrix.of ⁻¹' badOpenSet)` under Mathlib's stock 6D product Lebesgue measure on `Fin 3 → Fin 2 → ℝ` ([L2309–L2356](../Solution.lean#L2309-L2356)) | **Exact match** |
| Global existence and non-convergence on `badOpenSet` | `exists_global_solution` ([L2695–L2826](../Solution.lean#L2695-L2826)) proves global rank-preserving existence for *every* `FullColRank Φ0` via compact Gram fibers, `ContDiffOn ℝ 1`, `IsPicardLindelof.of_time_independent`, and smooth seam stitching (`stitch_local_solutions`, [L2529–L2693](../Solution.lean#L2529-L2693)). `positive_invariance_and_decay` and `tendsto_PiV_and_PiU` ([L2828–L3134](../Solution.lean#L2828-L3134)) prove exponential decay to $\Pi_V$ and convergence of $\|\Pi_{\operatorname{col}(\Phi(t))} - \Pi_U\|_{\mathrm{op}}$ to $\sqrt{761/762} > 0$ (hence $\not\to 0$). | **Exact match** |

---

## 2. Five Certified Terminal Declarations and Independent Replay

Namespace: `FrontierRL.BootstrappedTD454.Certificate` ([L3140–L3277](../Solution.lean#L3140-L3277)).

| Terminal Declaration | Target Type | Mathematical Content |
|---|---|---|
| `checkedModel` | `modelAdmissible` | Row-stochasticity of $P$, $\gamma = 4/5 \in (0, 1)$, $\Xi = I_3/3$, $G = I_3$, $L = I_3 - \gamma P$, real diagonalizability with strict gap $1 > 19/20 > 0$, positive definiteness $z^T L z > 0$, and Assumption 1 for all full-column-rank $\Phi \in \mathbb{R}^{3\times 2}$. |
| `checkedProjectors` | `projectors` | Symmetric idempotent characterizations and exact ranges of $\Pi_U$ and $\Pi_V$, characterization of $\Pi_{\operatorname{col}(\Phi)}$ via `unitNormal Φ`, exact distance $\|\Pi_{\operatorname{col}(\Phi)} - \Pi_V\|_{\mathrm{op}} = \|x(\Phi)\|_2$, and exact separation $\|\Pi_V - \Pi_U\|_{\mathrm{op}} = \sqrt{761/762} > 0$. |
| `checkedDynamics` | `dynamics` | Exact simplification of `tdRHS`, universal Gram conservation $\Phi(t)^T \Phi(t) = \Phi(0)^T \Phi(0)$ for $t \ge 0$, and the exact normal-vector ODE (Lemma 3) whenever $u_3(t) > 0$. |
| `checkedLyapunov` | `lyapunovContraction` | Sum-of-squares bounds $\frac{1}{3}\|x\|_2^2 \le x^T K x \le 8\|x\|_2^2$, $\mathcal{V}(\Phi) = x^T K x$, and pointwise contraction $\dot{\mathcal{V}} \le -\frac{1}{9}\|x\|_2^2 \le -\frac{1}{72}\mathcal{V}$ on the perturbation region. |
| `checkedDisproof` | `frl454Disproof` | End-to-end disproof bundling `modelAdmissible`, `projectors`, openness and strictly positive 6D Lebesgue measure of `badOpenSet`, membership of orthonormal `Phi_star`, global rank-preserving existence from every full-column-rank $\Phi_0$, and for every $\Phi_0 \in \mathcal{U}$ and every global rank-preserving solution from $\Phi_0$, exponential decay of $\mathcal{V}$, convergence $\|\Pi_{\operatorname{col}(\Phi(t))} - \Pi_V\|_{\mathrm{op}} \to 0$, and $\|\Pi_{\operatorname{col}(\Phi(t))} - \Pi_U\|_{\mathrm{op}} \to \sqrt{761/762} \ne 0$ (not $0$). |

### Independent replay verification (2026-12-22; re-confirmed 2026-12-23)

- **Byte-for-byte digest check:** `Solution.lean` SHA-256 = `2e316d6fa81f0a07bbc77311d293ebee0dcbe52913a427675fdcd12a19112bfe` (162,516 bytes), matching `verification.json` identically.
- **Independent compilation:** Re-executed `publication.certificates.compile_file` read-only in memory (2026-12-23, 41 s) with pinned Lean `4.24.0` (`797c613eb9b6d4ec95db23e3e00af9ac6657f24b`), Mathlib `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`, and flags `lean --trust=0 -M3600 -j2 -DwarningAsError=true Solution.lean`.
- **Replay result:** Exit code `0`, empty `stderr`, zero warnings, exact match across every field of `verification.json` (`command`, `source_sha256`, `lean`, `binary_sha256_on_review_host`, `platform`, `mathlib`, `mathlib_manifest_sha256`, `package_revisions`, `exit_code`, `stdout`, `stderr`, `checks`, `axioms`), differing only in `date` (`2026-12-22` → `2026-12-23`).
- **Axioms (all 5 terminal declarations):** `[propext, Classical.choice, Quot.sound]` only.
- **Hygiene audit:** All 25 imports are stock `Mathlib.*` modules; `set_option autoImplicit false`; zero `sorry`, `admit`, `axiom`, `unsafe`, `partial`, `native_decide`, `implemented_by`, `extern`, or custom `instance` declarations; passes `quality.boundary.check_content` (returns `None`).

---

## 3. Exact Scope Boundaries and Remaining Written Bridges

The core refutation of FRL-454 v1 is completely proved inside Lean with no mathematical gap. For full transparency, we document the exact scope boundary between the Lean certificate and the accompanying written manuscript:

1. **Two-sided derivative at $t = 0$ vs. right-derivative-only solutions on $[0, \infty)$:**
   - Both the existence and universal-trajectory conjuncts of `frl454Disproof` use two-sided `HasDerivAt (fun s i j => Φ s i j) (fun i j => tdRHS (Φ t) i j) t` for all $t \ge 0$ (which `exists_global_solution` genuinely achieves at $t = 0$ and all stitching seams).
   - If a reader instead considers a trajectory $\Psi : [0, \infty) \to \mathbb{R}^{3\times 2}$ assuming only a one-sided right derivative at $t = 0$, the fact that $\Psi$ coincides on $[0, \infty)$ with the certified two-sided solution follows from classical Picard–Lindelöf uniqueness (`tdField` is already proved `ContDiffOn ℝ 1` on the open domain `detNonzeroSet` in [L2414–L2491](../Solution.lean#L2414-L2491)), though ODE uniqueness on $[0, \infty)$ is not stated as an explicit conjunct of `frl454Disproof`.
2. **Range of `orthProj Φ`:**
   - `checkedProjectors` states `LinearMap.range Pi_U.mulVecLin = Submodule.span ℝ {v1, v2}` and the analogous identity for `Pi_V`. For `orthProj Φ`, it certifies symmetry, idempotency, and `orthProj Φ * Φ = Φ` (alongside the definition `orthProj Φ = Φ * (Φᵀ * Φ)⁻¹ * Φᵀ`), from which $\operatorname{range}(\operatorname{orthProj}(\Phi)) = \operatorname{col}(\Phi)$ is an immediate two-line algebraic consequence.
3. **Orthonormal (Stiefel manifold) measure convention:**
   - `checkedDisproof` proves `badOpenSet` is open in $\mathbb{R}^{3\times 2}$, has strictly positive 6D Lebesgue measure, and contains the exact orthonormal frame `Phi_star` (`Phi_starᵀ * Phi_star = 1`). Thus `badOpenSet ∩ V_2(ℝ³)` is a nonempty relatively open neighborhood of `Phi_star` in the Stiefel manifold $V_2(\mathbb{R}^3)$. Strictly positive Haar/surface measure on $V_2(\mathbb{R}^3)$ is noted in prose rather than constructed as a manifold measure in Lean.
4. **Supplementary results in [`manuscript.md`](../manuscript.md) outside the Lean certificate:**
   - Universal Gram conservation and global existence for arbitrary $(n, d, P, \gamma)$ (Section 1 of the manuscript; Lean proves this for our $(3, 2)$ model).
   - Minimality of $(n, d) = (3, 2)$ via universal almost-everywhere convergence for $d = 1$ and arbitrary $n \ge 2$ (Section 7 of the manuscript).
   - Exact reconciliation with Theorem 1 of Le Lan et al. (2023) at the eigenvector basis $[v_3, v_2 / 20]$ (Section 8).
   - Robustness to irreducibility / strict positivity via the explicit perturbation $P_\varepsilon = (1 - \varepsilon) P + \frac{\varepsilon}{3}\mathbf{1}\mathbf{1}^T$ at $\varepsilon = 1/100$ (Section 9).
   - Discount-factor admissibility upper bound $\gamma_{\mathrm{A1}} \approx 0.8563$, stability transition $\gamma_* = (580 - \sqrt{16780}) / 761 \approx 0.5919$, and numerical basin-size simulations (Section 9 and [`exercise.md`](../exercise.md)).
