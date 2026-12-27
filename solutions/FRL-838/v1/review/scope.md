# Formal correspondence and scope · FRL-838

The 15 checked declarations verify scalar and binary-testing steps. The sampled experiment, its Gaussian KL bound and concentration arguments are proved in the manuscript. [Frozen question](../../../../questions/FRL-838/v1/question.json) · [Manuscript](../manuscript.md) · [Lean source](../lean/Solution.lean)

| Clause | Lean correspondence and scope |
| --- | --- |
| Geometrically stable filters | `geom_bound` and `diff_bound` bound scalar sums on the stability interval. `power_contracts`, `filter_bound` and `filter_diff` give operator inequalities for powers of a contraction and their weighted sums. A finite-horizon shift is a contraction. |
| Exact Hankel geometry | `rankone_factor` checks the scalar entry factorization and `minor` checks the determinant after adding a common zero pole. The manuscript derives singular-value bounds from these factorizations. |
| Stationary prediction | `variance_interval` and `variance_contraction` check that the scalar Riccati update maps the proposed interval into itself and contracts there. `predictor_stable` and `predictor_coeff` bound the prediction pole and coefficients. The manuscript applies them to the exact stationary prediction Hankel with unit noise variances. |
| Two-moment upper bound | `ratio_error` uses a deterministic error premise on both moments and checks the error of their ratio. The manuscript derives the moment identities and probability guarantee for independent Gaussian inputs. |
| Lower bound | `entropy_term` and `testing_info` give binary information bounds. `scalar_lower` derives a sample requirement given both binary data processing and the Gaussian KL upper bound. The manuscript constructs the minimal systems, derives their Gaussian comparison, and turns disjoint pole-accuracy regions into a test. |
| Order and general dimension | The manuscript gives the order-zero versus one and order-one versus two statistical comparisons. In the latter the singular-value comparison uses the ordinary input Hankel. The scalar experiment fixes input and noise laws, stability margin and horizon. The general intrinsic-dimension question and finite-sample comparison of MOESP, N4SID and Ho–Kalman remain open here. |

Positive weak-mode strength ensures nonzero input and observation coefficients. Positive block lengths ensure that the scalar geometric factors contain the unit entry. The order-two singular-value comparison requires both block lengths at least two, so the certified minor has actual rows and columns. Human technical review is pending. Priority remains unestablished.
