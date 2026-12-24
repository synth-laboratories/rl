# Formal-to-Informal Correspondence Audit · FRL-456

This review audits `Solution.lean` (`2,077` lines, `93,174` bytes, SHA-256 `ce2d508b1c5e433b2eb8fcbff9b95291fb8ff3d1747e296894b36622297e04b9`) line-by-line against the frozen specification in `questions/FRL-456/v1/question.json` (SHA-256 `50fb3ac1fb1a47e4375bda3b96e4d704c8dfbe20cdd2aa60b00d3a8a9728a32b`).

## Independent Replay and Hygiene Verdict

**PASS (exact match, zero diff).**

- **Replay command:** Read-only in-memory call to `publication.certificates.compile_file` invoking pinned Lean 4.24.0 (`797c613eb9b6d4ec95db23e3e00af9ac6657f24b`, Mathlib `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`) with flags `--trust=0 -M3600 -j2 -DwarningAsError=true`.
- **Exit status:** `exit_code = 0`, empty `stderr`, zero warnings.
- **Receipt parity:** Exact diff `{}` against saved `verification.json` on all fields (`source_sha256`, `binary_sha256_on_review_host`, `mathlib_manifest_sha256`, `package_revisions`, `checks`, `axioms`, `stdout`, `stderr`, `exit_code`, `date`).
- **Target ordering:** All 6 certified targets in `targets.json` match the 6 `example` / `#print axioms` declarations at lines 2066–2077 of `Solution.lean` in exact order.
- **Axioms:** Strictly `["propext", "Classical.choice", "Quot.sound"]` across all 6 certified targets.
- **Hygiene & asset bounds:**
  - `set_option autoImplicit false` (line 13); only standard Mathlib imports (lines 1–11).
  - Token scan on proof body (pre-suffix, line comments stripped): zero occurrences of `sorry`, `admit`, `axiom`, `axioms`, `unsafe`, `partial`, `extern`, `run_cmd`, `macro`, `elab`, `native_decide`, `implemented_by`, `csimp`, `#`, or `/-` block comments.
  - Asset size `93,174` bytes `< 256,000` bytes (`250 KiB` cap), and `quality.boundary.check_content` passes with zero `BANNED` hits.

---

## Line-by-Line Correspondence Against `question.json`

| Frozen clause (`question.json`) | Formal counterpart in `Solution.lean` | Audit verdict |
| --- | --- | --- |
| Finite discounted MDPs with unknown transition and reward tables, rewards in $[0, 1]$, stochastic transition rows $P_{s,a}$ | `structure MDP (S A : ℕ)` (lines 95–100): `r : Fin S → Fin A → ℝ`, `hr : ∀ s a, 0 ≤ r s a ∧ r s a ≤ 1`, `P : Fin S → Fin A → Fin S → ℝ`, `hP_nonneg`, `hP_sum : ∀ s a, ∑ s', P s a s' = 1`. | **Exact match.** Hard instances `chainMDP_A`, `chainMDP_B` use `r ∈ {0, 1 - γ} ⊂ [0, 1]` and valid simplex rows in `Δ(Fin S)` for any `S ≥ 3 * 2^k - 2` and `A ≥ 1`. |
| Exact full-vector Bellman optimality oracle $T_\gamma(v)(s) = \max_a [r(s, a) + \gamma P_{s,a} v]$; no maximizing action or action-specific value returned | `bellmanOp hA M γ v s = Finset.univ.sup' _ (fun a => M.r s a + γ * inner (M.P s a) v)` (lines 103–106), returning `Fin S → ℝ` for arbitrary `v : Fin S → ℝ` and `0 < A`. | **Exact match.** |
| Known discount $\gamma_k = 1 - 1/(k+1)$ at budget $k \ge 1$; optimal value $V^*_\gamma$ satisfies $\|V^*_\gamma\|_\infty \le 1$ | `gammaSeq k = 1 - 1 / ((k : ℝ) + 1)` (line 1637); `supNorm` (lines 31–34, proved equal to Mathlib's `‖·‖` in `supNorm_eq_norm`, lines 84–89); `optValue` defined as the unique fixed point of `bellmanOp_contractingWith` (lines 154–179). Admissibility condition `supNorm (optValue ...) ≤ 1` enforced in `worstResidual` and `not_exists_little_o_upper_bound`; hard instances certify `= 1` (`supNorm_chainValA`, `supNorm_chainValB`, lines 865–900). | **Exact match.** |
| Deterministic method knows $k$ and state/action counts $(S, A)$; makes at most $k$ adaptive queries at arbitrary real vectors $v$ (no span restriction) and returns any (possibly unqueried) real vector $u_k$ | `DetAlg k S` (lines 196–198): `decide : (t : Fin k) → (Fin t → Fin S → ℝ) → Sum (Fin S → ℝ) (Fin S → ℝ)` (`.inl u` for early stopping at $0 \le q < k$, `.inr v` for querying any `v : Fin S → ℝ`), `finish : (Fin k → Fin S → ℝ) → Fin S → ℝ`. `UniformDetAlg := (k S A : ℕ) → DetAlg k S` (line 200). Execution `runAlg` (line 224). | **Exact match.** Conditioning `decide` on prior responses `(y_0, ..., y_{t-1})` alone is WLOG for deterministic algorithms since earlier queries are deterministic functions of earlier responses. Allowing arbitrary `(k, S, A)`-dependence is strictly stronger for a universal disproof. |
| Returned vector $u_k$ evaluated externally to the query budget; state and action counts are arbitrary finite positive integers and may depend on $k$ | `mdpResidual hA (alg k S A) M := supNorm (bellmanOp hA M (gammaSeq k) u - u)` where `u := runAlg (alg k S A) (bellmanOp hA M (gammaSeq k))` (lines 1829–1831). `worstResidual alg k` (lines 1833–1838) takes the `ENNReal` supremum `⨆` over all `S > 0`, `A > 0`, and admissible `M : MDP S A`. | **Exact match.** Using `ENNReal` avoids Mathlib's `Real.sSup` truncation to `0` on unbounded sets, faithfully handling algorithms with unbounded worst-case residual. |
| Negation of $\lim_{k \to \infty} k \sup_{M:\,\|V^*_{\gamma_k}\|_\infty \le 1} \|T_{\gamma_k} u_k - u_k\|_\infty = 0$ | Target 6 (`mainDisproof`, lines 2029–2051) proves for every `alg : UniformDetAlg`: (1) pointwise `∃ M` on every `S ≥ 3*2^k - 2, A > 0` with `‖V^*‖_∞ = 1` and `k * mdpResidual ≥ (1/2) aSeq (k+1) ≥ 1/8`; (2) `k * worstResidual ≥ ofReal ((1/2) aSeq (k+1)) ≥ ofReal (1/8)`; (3) `liminf (k * worstResidual) ≥ ofReal (1 / (2 * exp 1))`; (4) `¬ Tendsto (k * worstResidual) atTop (nhds 0)`; (5) direct real-valued refutation `¬ ∃ ε : ℕ → ℝ, Tendsto (k * ε k) atTop (nhds 0) ∧ ∀ k ≥ 1, ∀ S > 0, ∀ A > 0, ∀ M admissible, mdpResidual ≤ ε k`. | **Exact match (strictly stronger).** Both the `ENNReal` supremum formulation and the direct real upper-bound sequence formulation are independently refuted. |

---

## Certified Targets (`targets.json`, exact order)

| # | Declaration (`FrontierRL.BellmanQueries456.Certificate`) | Mathematical content verified |
| --- | --- | --- |
| 1 | `checkedContractionAndIndistinguishability` (`contractionAndIndistinguishability`) | Proposition 1.2 ($\gamma$-contraction in `supNorm` and unique Bellman fixed point for $\gamma \in [0, 1)$) and Lemma 1.4 (Indistinguishability of `runAlg` against any operator agreeing with a resisting oracle on all pre-halting queries). |
| 2 | `checkedHalvingMatching` (`halvingMatching`) | Lemma 2.1 (One-Step Halving and Matching: sorting permutation, lower median, convex pairing preserving disjointness, union, simplex/support, matching on $v$, and preservation of all prior linear functionals). |
| 3 | `checkedChainVsAbsorbing` (`chainVsAbsorbing`) | Lemma 3.1 (exact optimal values `chainValA` and `chainValB` with `supNorm = 1`, universal residual lower bound `((1 - γ) / 2) * γ ^ k` for all `u`, and exact simultaneous sharpness via `chainSharpVec`). |
| 4 | `checkedResistingOracleLowerBound` (`resistingOracleLowerBound`) | Theorem 4.1 (for every `k ≥ 1`, `A > 0`, `S ≥ 3 * 2^k - 2`, `γ ∈ (0, 1)`, and `alg : DetAlg k S`, existence of an indistinguishable MDP pair `(M_A, M_B)` with `‖V^*‖_∞ = 1` forcing max residual `≥ ((1 - γ)/2) * γ^k`, plus single-instance extraction). |
| 5 | `checkedElementaryExpBounds` (`elementaryExpBounds`) | Lemma 5.1 (strict monotonicity of `aSeq n = (1 - 1/n)^n` for `n ≥ 2`, `aSeq n ≥ 1/4`, `k / ((k + 1) * e) < aSeq (k + 1)`, and `aSeq (k + 1) → 1 / e`). |
| 6 | `checkedMainDisproof` (`mainDisproof`) | Corollary 5.2 (full resolution of FRL-456: pointwise `1/8` and `(1/2) aSeq (k+1)` bounds, `ENNReal` supremum lower bounds, `liminf ≥ 1/(2e)`, refutation of `k * worstResidual → 0`, and direct refutation of any real `o(1/k)` uniform upper bound `ε`). |

---

## Remaining Bridge and Honest Scope Notes

- **Formal bridge for the frozen question:** **None.** Every component of the binary question in `questions/FRL-456/v1/question.json`—finite discounted MDPs with $r \in [0, 1]$ and stochastic rows, exact full-vector Bellman optimality oracle without action leakage, arbitrary deterministic adaptive $k$-query algorithms with early stopping and no span restriction, external residual evaluation, $\gamma_k = 1 - 1/(k+1)$, $\|V^*_{\gamma_k}\|_\infty \le 1$, and negation of $k \sup \|T_{\gamma_k} u_k - u_k\|_\infty \to 0$—is proved inside Lean 4 with standard axioms only.
- **Technical correspondence notes:**
  1. **Indexing alignment:** Rounds and group indices in `Solution.lean` are $0$-indexed (`τ : Fin k`, `j : Fin k`, `mid = π ⟨m - 1, _⟩`), matching the $1$-indexed notation in the original draft up to the shift $\tau_{\text{1-idx}} = \tau_{\text{0-idx}} + 1$. In particular, `μ_match` (`τ.1 ≤ j.1`) and `y_layer_le` / `y_layer_gt` (`j.1 ≤ τ.1` vs `τ.1 < j.1`) align identically with the 5-case consistency check.
  2. **Proof technique for Lemma 3.1(3):** `Solution.lean` proves `chain_residual_lower_bound` (lines 903–936) via the concise contraction inequality `(1 - γ) * supNorm (u - optValue ...) ≤ supNorm (bellmanOp ... u - u)` (`mul_supNorm_sub_optValue_le`, lines 181–194) evaluated at any $s_U \in U_k$, rather than the equivalent scalar layer-averaging proof; both prove the identical statement `((1 - γ) / 2) * γ ^ k ≤ max ...` for all `u : Fin S → ℝ`.
  3. **Universe specialization in Target 1:** The theorem `indistinguishability` (line 386) is universe-polymorphic in `σ : ℕ → Type*`, while the wrapper proposition `Certificate.contractionAndIndistinguishability` (line 1940) fixes `σ : ℕ → Type` (universe `0`), which already encompasses `DyadicState k S γ : ℕ → Type` and all concrete oracle state spaces over `Fin S` and `ℝ`.
  4. **Scope of the prose discussion:** Section 6 of `manuscript.md` (comparison with Anchored VI, Halpern iteration, fixed-dimension $O(S_0 \log(1/\varepsilon))$ algorithms, and the open extension to randomized algorithms) is contextual commentary outside the Lean certificate and is not required to settle FRL-456.
  5. Independent human peer review and priority confirmation remain pending.
