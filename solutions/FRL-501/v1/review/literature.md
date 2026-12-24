# Literature and Novelty Audit — FRL-501 v1

**Audit date:** 2026-12-22
**Frozen question:** `FRL-501 v1` — *Can repeated task cycles achieve the optimal forgetting rate?*
**Archived question SHA-256:** `46bc38012eaac7caf811d15046abd2e3678bc112b1d5c48afa237c701df27fc7`
**Disposition:** **No matching resolution located as of 2026-12-22.** Priority confirmation and independent human technical review remain pending.

---

## 1. Attribution and Provenance of the Question

The underlying open problem was posed by **Halyun Jeong, Mark Kong, Deanna Needell, William Swartworth, and Rachel Ward** in *Nearly Optimal Bounds for Cyclic Forgetting*, NeurIPS 2023 (Section 5, *Future Work*, p. 9):

> *"It is not clear that this yields a completely optimal bound for forgetting. Is it possible to improve $O(T^2/m)$ to $O(T/m)$ matching the lower bound of [Evr+22]?"*

Their Theorem 1 (p. 4) proves a dimension-independent upper bound of $O(T^2/m)$ on last-iterate cyclic forgetting by characterizing the union of all numerical ranges of products of $T$ orthogonal projections as a sinusoidal spiral and invoking a Crouzeix–Palencia-type polynomial bound, while their Lemma 2 (p. 5) establishes a tighter $O(T/m)$ estimate on successive cycle-product differences $\|(U^m - U^{m+1}) w_0\|_2^2$. Earlier, **Itay Evron, Edward Moroshko, Rachel Ward, Nathan Srebro, and Daniel Soudry** (*How catastrophic can catastrophic forgetting be in linear regression?*, COLT 2022, Theorem 11, p. 10) proved the matching worst-case lower bound $\Omega(T/m)$ (specifically $T^2/(24ek)$ for $k = mT$ and $m \ge T \ge 3$) together with exact $O(1/k)$ decay for $T = 2$ (Theorem 10, p. 9) and $O(T/m)$ for symmetric cycle products.

**FrontierRL (`FRL-501 v1`)** froze this direction as a single universal-constant statement over all integers $T \ge 2$, $m \ge 1$, $d \ge 1$, all real matrices $X_1, \dots, X_T$ with $d$ columns, arbitrary positive row counts, and $\|X_i\|_{\mathrm{op}} \le 1$, and all unit vectors $w_0 \in \mathbb{R}^d$:
$$
\exists C > 0 \quad \forall T, m, d, X_1, \dots, X_T, w_0, \qquad
\frac{1}{T}\sum_{i=1}^{T}\|X_i w_{mT}\|_2^2 \le C\,\frac{T}{m},
\qquad w_{mT} = (P_T \cdots P_1)^m w_0.
$$
The original $O(T^2/m)$ vs. $O(T/m)$ direction is attributed to Jeong et al. (2023) (building on Evron et al., 2022); the explicit normalization and quantifier order are FrontierRL's frozen specification.

---

## 2. Closest Prior Results and Exact Mismatches

| Paper | Venue / Version | Direct URL | Closest Theorem / Lemma | Exact Assumption / Quantifier Mismatch |
| --- | --- | --- | --- | --- |
| Jeong, Kong, Needell, Swartworth, Ward | NeurIPS 2023 | https://proceedings.neurips.cc/paper_files/paper/2023/file/d72ae75abaa70a3b19c5d4f436c680d1-Paper-Conference.pdf | Theorem 1 (p. 4): $O(T^2/m)$ forgetting upper bound; Lemma 2 (p. 5): $O(T/m)$ bound on $\|(U^m - U^{m+1}) w_0\|_2^2$; Section 5 (p. 9): poses improvement to $O(T/m)$. | Proves $O(T^2/m)$ for forgetting and $O(T/m)$ only for successive iterate differences, not for forgetting; explicitly leaves $O(T/m)$ forgetting open. |
| Evron, Moroshko, Ward, Srebro, Soudry | COLT 2022 | https://proceedings.mlr.press/v178/evron22a/evron22a.pdf | Theorem 10 (p. 9): tight $O(1/k)$ for $T=2$; Theorem 11 (p. 10): lower bound $T^2/(24ek) = \Omega(T/m)$ for $m \ge T \ge 3$, upper bounds $O(T^2\min(1/\sqrt{k}, d/k))$, and $O(T/m)$ for symmetric cycle products. | Lower bound is only $\Omega(T/m)$, which is consistent with a universal $C T/m$ bound; $O(T/m)$ upper bound holds only for $T=2$ or symmetric cycle products, not general non-symmetric cycles $P_T\cdots P_1$. |
| Reich, Zalas | *Numerical Algorithms* 94 (2023), arXiv:2205.13843v2 | https://arxiv.org/pdf/2205.13843v2 | Theorem 4.3, Eq. (4.29) (p. 15), Remark 4.8 (p. 20): root-mean-squared distance to individual subspaces is $o(1/\sqrt{m})$, i.e., $o(1/m)$ squared residual for each fixed collection of subspaces and fixed $w_0$; $O(m^{-1/2})$ sharpness when $\sum M_i^\perp$ is non-closed. | Fixed-instance asymptotic ($m \to \infty$ with fixed subspaces); does not quantify uniform dependence on $T$ over varying finite-dimensional subspace families. |
| Badea, Seifert | *J. Approx. Theory* 205 (2016) | https://arxiv.org/abs/1506.03666 | Ritt operator bounds for $(P_N \cdots P_1)^n x \to P_{\mathcal{M}} x$: exponential convergence vs. arbitrarily slow convergence dichotomy; $o(n^{-\alpha})$ on dense subsets. | Measures convergence to the intersection projection $P_{\mathcal{M}} x$ for a fixed subspace family, not uniform-in-$(d, T, m)$ forgetting residuals. |
| Evron, Levinstein, Schliserman, Sherman, Koren, Soudry, Srebro | ALT 2026, arXiv:2504.04579v3 | https://arxiv.org/pdf/2504.04579v3 | Table 1 (p. 6) and Theorems 7–10 (pp. 7–8): dimension-independent expected forgetting rates for random with-replacement and without-replacement task orderings via SGD equivalence. | Random task orderings (expected forgetting), not deterministic cyclic ordering. Crucially, Table 1 (2026) still records deterministic cyclic forgetting as $O(T^3/k) = O(T^2/m)$ upper and $\Omega(T^2/k) = \Omega(T/m)$ lower, confirming the gap remained open in 2026. |
| Xu, Ma | arXiv:2604.13460 (2026) | https://arxiv.org/abs/2604.13460 | Exact operator identity and exponential decay for expected historical forgetting under i.i.d. task sampling from a fixed task distribution in finite dimension. | Studies i.i.d. random draws from a fixed finite-dimensional task distribution rather than worst-case deterministic cycles uniformly over dimension $d$ and task count $T$. |
| Dereziński, Dong | arXiv:2606.29593v1 (2026) | https://arxiv.org/pdf/2606.29593v1 | Theorem 3.1 and Corollaries 3.2–3.3 (pp. 8–9): optimal $O(1/k)$ expected residual rate for randomized Kaczmarz and independent quadratic interpolation SGD via a positive-contraction theorem. | Randomized (i.i.d.) task selection and expected forgetting; does not apply to deterministic cyclic non-self-adjoint projection products $P_T\cdots P_1$. |
| Yu, Diakonikolas | arXiv:2609.32034v1 (2026) | https://arxiv.org/pdf/2609.32034v1 | Theorem 1 and Section 1.2 (p. 3): tight geometry-dependent last-iterate convergence bounds for classical cyclic single-row Kaczmarz in terms of row norms, row correlations, matrix rank, and singular values. | Bounds depend on rank and row correlations (not dimension- and geometry-independent in $T$ and $m$) and restrict to single-row projections; neither proves nor disproves a uniform $C T/m$ forgetting bound. |
| Schliserman, Koren | arXiv:2610.25469v1 (2026) | https://arxiv.org/pdf/2610.25469v1 | Appendix A.2, Corollary 3 (pp. 19–20): $O(1/k)$ expected last-iterate forgetting for unregularized linear regression under independent random task draws. | Independent random task draws (expected loss), not deterministic cyclic ordering. |
| Mahdaviyeh, Lucas, Ren, Tolias, Zemel, Pitassi; Cao, Cheng, Shen | 2025–2026 preprints | https://arxiv.org/ (indexed via search) | Sample-replay amplification of forgetting (Mahdaviyeh et al., 2025); single-pass online Shuffle SGD continual-learning upper bounds (Cao, Cheng, Shen, 2026). | Different procedures (exemplar replay / single-pass online SGD), not multi-cycle exact-fit deterministic projections. |

---

## 3. Search Log (Executed 2026-12-22)

All queries were run via `search_web` on 2026-12-22 covering published proceedings, arXiv preprints through December 2026, author publication lists (Swartworth, Jeong, Kong, Needell, Ward, Evron), adjacent operator-theory literature, and public AI/formal-proof indices:

1. `"Nearly Optimal Bounds for Cyclic Forgetting" Jeong Needell Swartworth Ward` — located NeurIPS 2023 proceedings and OpenReview record; no later revision or erratum resolving Section 5.
2. `"Cyclic Forgetting" "T/m" OR "T^2/m" OR "T^3/k" OR "T^2/k" continual learning projections` — returned NeurIPS 2023 paper; no tightening or disproof of $O(T/m)$.
3. `"From Continual Learning to SGD and Back" Evron 2504.04579 cyclic forgetting` — verified ALT 2026 random-ordering results; deterministic cyclic gap unchanged.
4. `"Tight Convergence Bounds for the Classical Kaczmarz Method" 2609.32034 Yu Diakonikolas` — verified geometry/rank-dependent single-row cyclic Kaczmarz bounds.
5. `"How AI settled the complexity of the oldest SGD algorithm" 2606.29593 Derezinski Dong` — verified randomized Kaczmarz $O(1/k)$ result; deterministic cyclic order not addressed.
6. `"cyclic projections" lower bound "log" OR "T/m" OR "T^2/m" orthogonal projections product powers` — returned Evron et al. (2022), Swartworth et al. (2023), Reich–Zalas (2023); no $\omega(T/m)$ or $\Omega((T/m)\log(m/T))$ lower bound located.
7. `"Nearly Optimal Bounds for Cyclic Forgetting" 2024 OR 2025 OR 2026 citing OR follow-up OR counterexample OR "lower bound"` — surfaced Xu & Ma (`arXiv:2604.13460`), Cao–Cheng–Shen (2026), Mahdaviyeh et al. (2025); none resolves deterministic cyclic $O(T/m)$.
8. `"Swartworth" OR "Jeong" "cyclic forgetting" OR "sinusoidal spiral" "projections" 2024 OR 2025 OR 2026` — no follow-up resolving the cyclic forgetting gap.
9. `"cyclic forgetting" "lower bound" OR "disprove" OR "counterexample" OR "optimal" 2024 OR 2025 OR 2026` — only Evron et al. (2022) $\Omega(T/m)$ and Jeong et al. (2023) $O(T^2/m)$ appeared.
10. `"Near-Optimal Last-Iterate Convergence of SGD in the Smooth Interpolation Regime" 2610.25469 Schliserman Koren` — verified i.i.d. random task setting.
11. `"Polynomial Estimates for the Method of Cyclic Projections" Reich Zalas "2205.13843" OR "Badea" "Seifert" "products of orthogonal projections"` — verified fixed-subspace asymptotic and Ritt-operator scope.
12. `("cyclic forgetting" OR "FRL-501" OR "sinusoidal spiral") ("Lean" OR "Hexagon" OR "We-Solve" OR "MathAudit" OR "disproof" OR "holonomy")` — no public AI resolution or formal Lean disproof located.
13. `"From Order to Distribution: An Exact Operator Framework for Forgetting in Continual Learning" 2604.13460` — verified i.i.d. distribution framework mismatch.
14. `"Badea" "Seifert" "products of orthogonal projections" "Ritt" OR "asymptotic" rate` — verified fixed-collection convergence to intersection mismatch.
15. `"Nearly Optimal Bounds for Cyclic Forgetting" arxiv OR "Future Work" OR "Section 5" OR "Theorem 1" OR "Lemma 2"` — verified exact Section 5 open problem.
16. `"William Swartworth" ("forgetting" OR "projections" OR "Kaczmarz") 2024 OR 2025 OR 2026` — verified recent papers (PODS 2026 streaming forget model `arXiv:2508.07067`, SODA 2025 eigenvalue sketching, 2026 tensor compressive sensing); none addresses cyclic linear-regression forgetting.
17. `"How catastrophic can catastrophic forgetting be in linear regression" Evron Theorem 10 Theorem 11 cyclic` — verified Theorems 10 and 11 bounds.
18. `"product of orthogonal projections" "sinusoidal spiral" OR "asymptotic regularity" "T^2" OR "log" lower bound` — no matching counterexample located.
19. `"Halyun Jeong" OR "Mark Kong" OR "Deanna Needell" OR "Rachel Ward" "cyclic forgetting" 2024 OR 2025 OR 2026` — no follow-up resolving Section 5.
20. `"Replay Can Provably Increase Forgetting" Mahdaviyeh OR "Formalizing Forgetting: Theory of Forgetting for Online Continual Learning"` — verified procedural mismatch (replay / single-pass online SGD).
21. `"A^m(1-A)" OR "A^m - A^{m+1}" "product of projections" OR "products of orthogonal projections" "lower bound" OR "sinusoidal"` — no operator-theoretic refutation located.
22. `"Nearly Optimal Bounds for Cyclic Forgetting" "arXiv" OR "2306" OR "2305" OR "2310" OR "2311" OR "240" OR "250" OR "260"` — confirmed NeurIPS 2023 proceedings version is the authoritative source.
23. `"Nearly Optimal Bounds for Cyclic Forgetting" "Future Work" OR "closing this gap" OR "tight" OR "O(T/m)" OR "T/m"` — retrieved exact Section 5 quote confirming $O(T^2/m)$ vs. $O(T/m)$ was left open.
24. `"sinusoidal spiral" "Crouzeix" "projections" "Swartworth" OR "Jeong" OR "Needell"` — confirmed sinusoidal-spiral characterization is used for the upper bound only.
25. `"T^2/(24ek)" OR "T^2 / (24ek)" OR "24ek" "Evron" forgetting cyclic` — confirmed Evron et al.'s $\Omega(T/m)$ lower bound.

---

## 4. Coverage Limitations

Web search through December 22, 2026 inspected public proceedings, arXiv preprints, author bibliographies, and indexed formal-proof registries, and located no prior resolution of `FRL-501 v1` (nor any prior $\omega(T/m)$ lower bound for deterministic cyclic forgetting). Search indexing cannot rule out very recent unindexed preprints, workshop notes, theses, or private work. Independent human technical review and priority verification remain outstanding.
