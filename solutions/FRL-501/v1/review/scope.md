# Lean Correspondence and Scope Review — FRL-501 v1

**Audit date:** 2026-12-22
**Frozen question:** [question.json](../../../../../../FrontierRL-public/questions/FRL-501/v1/question.json) (revision `v1`, SHA-256 `46bc38012eaac7caf811d15046abd2e3678bc112b1d5c48afa237c701df27fc7`)
**Formal source:** [Solution.lean](../Solution.lean) (4,451 lines, SHA-256 `6f65b0fee98801d4c73989fb6674a7f0315b06beb4cc154ff065548d8eece7af`)
**Verification receipt:** [verification.json](../verification.json)
**Correspondence verdict:** **PASS — complete, non-vacuous formalization of the full negated universal conjecture, independently replayed with zero warnings and standard axioms only.**

---

## 1. Line-by-Line Correspondence with the Frozen Question

| Frozen specification (`question.json`) | Formalization in `Solution.lean` | Audit verdict |
| --- | --- | --- |
| Integers $T \ge 2$, $m \ge 1$, $d \ge 1$ | `(T m d : ℕ), 2 ≤ T → 1 ≤ m → 1 ≤ d` ([lines 4296–4299](../Solution.lean#L4296-L4299)) | **Exact match.** Concrete counterexample has $T = R^3 + 1 \ge 217$, $m = R^4 \ge 1296$, $d = 32 R^7 \ge 1$ for $R \ge 6$ (and $m \ge T \ge 3$). |
| $T$ real matrices $X_i$ with $d$ columns, arbitrary positive row counts, Euclidean operator norm $\le 1$ | `(rows : Fin T → ℕ), (∀ i, 1 ≤ rows i) → (X : (i : Fin T) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin (rows i))), (∀ i, ‖X i‖ ≤ 1)` ([lines 4300–4302](../Solution.lean#L4300-L4302)) | **Exact match** up to the canonical isometric isomorphism between real `rows i × d` matrices with spectral norm and real continuous linear maps between finite-dimensional Euclidean spaces (`EuclideanSpace ℝ (Fin d)` to `EuclideanSpace ℝ (Fin (rows i))`). Mathlib's `‖X i‖` is the genuine operator norm induced by Euclidean $\ell^2$ norms. |
| Orthogonal projection $P_i$ onto $\ker(X_i)$ | `def kernelProj A := (LinearMap.ker A.toLinearMap).starProjection` ([lines 55–58](../Solution.lean#L55-L58)) | **Exact match.** Mathlib's `Submodule.starProjection` is `K.subtypeL.comp K.orthogonalProjection`, i.e., the orthogonal projection onto $\ker(X_i)$ as an endomorphism of `EuclideanSpace ℝ (Fin d)`. Verified non-vacuously via `Submodule.eq_starProjection_of_mem_of_inner_eq_zero` in `realProj_of_complexProj` ([lines 719–777](../Solution.lean#L719-L777)). |
| Fixed training order $1, 2, \dots, T$: $U = P_T \cdots P_1$ | `def composeRange` ([lines 27–30](../Solution.lean#L27-L30)) and `def cyclicOperator` ([lines 61–64](../Solution.lean#L61-L64)) | **Exact match.** Recursion `composeRange (n+1) P = (P (Fin.last n)).comp (composeRange (fun i => P i.castSucc))` applies task `0` first and task `T-1` last, i.e., $P_T \circ \cdots \circ P_1$. Also proved equal to `(List.ofFn P).reverse.foldl ContinuousLinearMap.comp id` in `composeRange_eq_list_foldl` ([lines 43–51](../Solution.lean#L43-L51)). |
| $m$ complete cycles: $w_{mT} = (P_T \cdots P_1)^m w_0$ with $\|w_0\|_2 = 1$ | `def cyclicIterate X m w₀ := ((cyclicOperator X) ^ m) w₀` ([lines 67–70](../Solution.lean#L67-L70)), `(w₀ : EuclideanSpace ℝ (Fin d)), ‖w₀‖ = 1` ([line 4303](../Solution.lean#L4303)) | **Exact match.** Multiplication in `E →L[ℝ] E` is composition (`pow_succ'`), so `((cyclicOperator X) ^ m) w₀` applies `P_T ⋯ P_1` exactly $m$ times. |
| Forgetting: $\frac{1}{T}\sum_{i=1}^T \|X_i w_{mT}\|_2^2$ | `def forgetting X w := (1 / (T : ℝ)) * ∑ i : Fin T, ‖X i w‖ ^ 2` ([lines 73–76](../Solution.lean#L73-L76)) | **Exact match.** |
| Target universal conjecture negated: $\neg \exists C > 0\, \forall \dots, F \le C T/m$ | `theorem disproof_universal` ([lines 4296–4308](../Solution.lean#L4296-L4308)) and `theorem disproof_square` ([lines 4257–4294](../Solution.lean#L4257-L4294)) | **Exact match.** Quantifier order is verbatim the negation of the frozen `TeX` statement; `disproof_square` further rules out any universal $C$ even restricted to square $d \times d$ orthogonal projections $X_i = I_d - P_i$. |

---

## 2. Six Certified Targets

All six terminal declarations live in namespace `FrontierRL.CyclicForgetting501.Certificate` ([lines 4313–4451](../Solution.lean#L4313-L4451)) and are checked by explicit `example : <target> := <checked>` and `#print axioms <checked>` pairs:

| Target | Lines | Mathematical content checked in Lean |
| --- | --- | --- |
| `checkedProjections` | [4317–4336](../Solution.lean#L4317-L4336) | Realification $\iota : \mathbb{C}^D \simeq_{\mathbb{R}} \mathbb{R}^{2D}$ is an $\mathbb{R}$-linear isometry with $\langle \iota u, \iota v\rangle_{\mathbb{R}} = \operatorname{Re}\langle u, v\rangle_{\mathbb{C}}$; for all $R \ge 6$, the instance has $d = 32 R^7$, $T \ge 2$, $m \ge 1$, $\|X_i\| \le 1$, $P_i = \operatorname{starProjection}(\ker X_i)$, $\|w_0\| = 1$, and exact list-fold order $P_T \cdots P_1$. |
| `checkedBlochForgetting` | [4338–4359](../Solution.lean#L4338-L4359) | Unitary DFT isometry & inversion; exact Bloch cycle action $(P_K^{\mathbb{C}} \cdots P_1^{\mathbb{C}})(\mathcal{F} v) = \mathcal{F}(S v)$; cutoff action $P_T^{\mathbb{C}}(\mathcal{F} v) = \mathcal{F}(\Pi_{[0, N)} v)$; $m$-cycle iteration $(P_T^{\mathbb{C}} \cdots P_1^{\mathbb{C}})^m(\mathcal{F} v_0) = \mathcal{F}((\Pi_{[0, N)} S)^m v_0)$; exact $H^{1/2}$ forgetting identity $F(v) = \frac{2K}{K+1}\sum_q p_q(1-p_q)|\hat{v}[q]|^2$ on $\operatorname{im}(\Pi_{[0, N)})$. |
| `checkedShiftApprox` | [4361–4380](../Solution.lean#L4361-L4380) | Unit norm of the 3-fold box wave packet $v_0$, middle-third real lower bound $v_0[x] \ge 1/(2\sqrt{L_0})$, and uniform pointwise shift approximation $\|S^m v_0 - S_0^m v_0\|_\infty < 1/(4\sqrt{L_0})$. |
| `checkedCliffBlowup` | [4382–4394](../Solution.lean#L4382-L4394) | Finite $H^{1/2}$ kernel bound $\sum_{h=1}^H \sin^2(\pi p h)/h^2 \le 24 p(1-p)$ and proxy cliff lower bound $h12Forgetting(v_{\mathrm{proxy}}) \ge \ln(R)/(234{,}000 R)$. |
| `checkedTailError` | [4396–4410](../Solution.lean#L4396-L4410) | Exact ring telescoping identity $A B^m - (AB)^m = \sum_{k=1}^{m-1} (AB)^{m-1-k} A B (1-A) B^k$ and Parseval truncation error bound $\|v_{\mathrm{proxy}} - v_{\mathrm{true}}\|_2 \le 13{,}000 \ln(R)/R^2$ for all $R \ge 6$. |
| `checkedDisproof` | [4412–4432](../Solution.lean#L4412-L4432) | Quantitative lower bound $\frac{1}{1{,}874{,}048}\frac{T}{m}\ln R \le F(w_{mT})$ for all $R \ge 13{,}000{,}000$, full negation `disproof_universal`, and square-matrix negation `disproof_square`. |

Public `example` and `#print axioms` checks appear at [lines 4438–4451](../Solution.lean#L4438-L4451).

---

## 3. Security, Hygiene, and Independent Replay Verification

1. **Imports & options:** Only 14 standard Mathlib modules (inner-product spaces, projections, trigonometric bounds/derivatives, logarithms, mean-value theorem, and standard tactics) plus `set_option autoImplicit false`.
2. **Forbidden token audit:** Zero occurrences of `sorry`, `admit`, `axiom`, `unsafe`, `implemented_by`, `native_decide`, `extern`, `partial`, `meta`, or `opaque`.
3. **Natural-number subtraction audit:** Every `ℕ` subtraction (`instXc`, `instN`, `N - L₀`, `x.val - m`, `m - 1 - k`, `x.val - x_c - k`, `M - 1 - x_c - k`, and `box3_middle_lower` index expressions) is guarded by explicit inequalities discharged by `omega`, with zero underflow traps.
4. **Sign and wraparound audit:**
   - The DFT uses $e^{-i 2\pi q x / M}$; `S0_op M = shiftLeftOp M (M - 1)` is the cyclic right shift $x \mapsto (x - 1) \bmod M$, whose proved multiplier is $e^{-i 2\pi q / M}$, matching $\lambda(p_q) = e^{-i 2\pi p_q} \mu(p_q)^K$.
   - Because `mu K 0 = 1` and `mu K 1 = 1` ([lines 2175–2180](../Solution.lean#L2175-L2180)), the frequency-difference wraparound step $q = M - 1 \to 0$ in `norm_phaseDiffOp_uk_le` ([lines 3638–3740](../Solution.lean#L3638-L3740)) is continuous and Lipschitz-bounded with zero jump discontinuity.
5. **Independent read-only replay (2026-12-22):**
   - Verified `shasum -a 256 Solution.lean` = `6f65b0fee98801d4c73989fb6674a7f0315b06beb4cc154ff065548d8eece7af` (byte-for-byte identical to `verification.json`).
   - Independently re-ran `publication.certificates.compile_file` in read-only memory (without modifying `verification.json`) under pinned Lean `797c613eb9b6d4ec95db23e3e00af9ac6657f24b` (4.24.0) and Mathlib `f897ebcf72cd16f89ab4577d0c826cd14afaafc7` with flags `--trust=0 -M3600 -j2 -DwarningAsError=true`.
   - Result: `exit_code = 0`, `stderr = ""`, duration `1m16s`, all 6 targets depend strictly on `[propext, Classical.choice, Quot.sound]`, and every receipt field (`command`, `source_sha256`, `lean`, `binary_sha256_on_review_host`, `mathlib`, `mathlib_manifest_sha256`, `package_revisions`, `exit_code`, `stderr`, `checks`, `axioms`) matched the saved `verification.json` identically.

---

## 4. What Remains Outside the Lean Certificate

The core disproof of `FRL-501 v1` is completely formalized in Lean with no missing proof steps. Only the following peripheral bridges and expository remarks lie outside `Solution.lean`:

1. **Matrix-to-linear-map identification:** `Solution.lean` quantifies over continuous linear maps `EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin (rows i))` equipped with the Euclidean operator norm rather than `Matrix (Fin (rows i)) (Fin d) ℝ` via `Matrix.toEuclideanLin`. Because the standard orthonormal basis gives a canonical isometric isomorphism between the two spaces that preserves kernels, operator norms, and quadratic residuals, this translation is completely standard and gap-free.
2. **Optional full-row-rank reformulation:** The Lean witness uses square orthogonal projections $X_i = I_d - P_i \in \mathbb{R}^{d \times d}$ (which are literally admissible under `question.json`, having positive row count $d = 32 R^7 \ge 1$ and $\|X_i\|_{\mathrm{op}} \le 1$). The remark in [manuscript.md](../manuscript.md) that replacing each $X_i$ by a full-row-rank matrix whose rows form an orthonormal basis of $\operatorname{im}(P_i)^\perp$ preserves $\ker(X_i)$, $\|X_i\|_{\mathrm{op}} = 1$, and all residuals $\|X_i w\|_2^2$ is a written linear-algebra observation outside Lean.
3. **Compatibility commentary, small-$R$ threshold, and empirical simulations:** The discussion of consistency with Jeong et al.'s $O(T^2/m)$ bound, the time-averaged $O(T/m)$ bound, the $T=2$ / symmetric case, the uncertified sharper threshold $R \ge 160{,}000$, and the numerical scaling tables in [manuscript.md](../manuscript.md) and [exercise.md](../exercise.md) are written analysis outside the formal certificate.
4. **External priority and human review:** Formal verification certifies mathematical correctness of the Lean theorem only; priority confirmation and human technical review remain pending.
