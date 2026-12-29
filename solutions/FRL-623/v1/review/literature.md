# Prior results and the claims here

## The matrix question

[Koolen and van Erven, pp. 3–5 and 12](https://proceedings.mlr.press/v40/Koolen15a.pdf#page=12) supply the starting ideas of iProd and Squint. The discussion immediately before §5 anticipates matrix prediction. Theorem 8 concerns Component iProd on a subset of a cube, with a cost per coordinate. Section 5 asks more general questions about learning rates, ranges and lower bounds. The explicit spectraplex inequality on this page is FrontierRL’s formulation.

The catalogue’s section reference for [Tsuda, Rätsch and Warmuth](https://www.jmlr.org/papers/volume6/tsuda05a/tsuda05a.pdf#page=9) needs care. Equation (2.3) gives the trace inequality, §3 analyzes matrix exponentiated gradient and §4 treats DefiniteBoost. [Kotłowski and Neu, §5](https://proceedings.mlr.press/v99/kotlowski19a/kotlowski19a.pdf#page=11) discuss bandit PCA. Our learner sees the entire matrix.

[Gong, Li, Wang and Zhang, Theorem 23](https://arxiv.org/pdf/2509.08911#page=25) already prove a comparator-entropy result with elapsed time and an additive square-root time term. [Mhammedi, Koolen and van Erven, Theorem 3](https://arxiv.org/pdf/1902.10797v2#page=6) adapt to range in the vector problem and credit Cutkosky for the clipping argument. These results motivate separate comparisons in §§3–6.

[Negrea et al., Theorem 1](https://arxiv.org/pdf/2110.14804#page=19) give a sharp leading term for expected quantile regret measured against an order statistic of losses. Our entropy example uses a uniform subspace comparator and its realized second moment. The two-direction anytime lower bound applies the [martingale iterated logarithm law](https://doi.org/10.1007/BF00533299).

The proposed linear result combines a single trace budget with a delayed grid to charge relative entropy and the comparator’s own operator second moment. The paper also proposes a sharp leading term in two limiting regimes and an interpolation law for a penalized game. The latter restricts the comparator entropy and allows knowledge of the horizon.

## The logarithmic game

[Li and Tseng, Theorem 1.1](https://arxiv.org/pdf/2610.21273v1#page=4) already show why a quadratic power of dimension occurs for logarithmic regret. Their [p. 12](https://arxiv.org/pdf/2610.21273v1#page=12) asks for the minimax rate and sharper constants. [Tseng et al.](https://proceedings.mlr.press/v272/tseng25a.html) study algorithms. Theorem 4 here proposes a uniform rate across dimensions and horizons. Its upper bound uses existence arguments. The measurement lower bounds draw on [quantum tomography](https://arxiv.org/abs/1508.01797). The shifted determinant factor has a related precedent in [Bures volume](https://arxiv.org/abs/quant-ph/0304041).

**Earlier lower-bound claim.** [Senge, §10.30.21, pp. 88–89](https://arxiv.org/pdf/2612.01141#page=88) reports the November 2026 LAIF claim for the complex game with leading coefficient $(d^2-1)/2$. That account describes mutual information under uniform rank-one measurements and linear inversion. It gives a numerical dimension correction through $d=10^5$. Its status is a claim with scalar proofs and numerical checks. We credit that argument for the long-horizon lower bound. Section 10 here uses a finite measurement and a conditioned cube to treat both fields with a uniform remainder. The upper estimates, the other horizons and the fixed-dimension additive constant are separate claims.

The finite measurement uses the established fourth-design bound discussed by [Matthews, Wehner and Winter, (15) and Lemma 11](https://arxiv.org/pdf/0810.2327#page=10), following [Ambainis and Emerson](https://arxiv.org/abs/quant-ph/0701126). [Koolen, Kotłowski and Warmuth](https://proceedings.neurips.cc/paper_files/paper/2011/file/3493894fa4ea036cfc6433c3e2ee63b0-Paper.pdf#page=8) analyze matrix Shtarkov for the entropic loss. They also discuss the log trace loss, provide the two-dyad bisector and report finding a counterexample to equality with the classical minimax value. The measurement optimization after this bisector step gives our two-step value.

The classical portfolio result of [Ordentlich and Cover](https://statistics.stanford.edu/technical-reports/cost-achieving-best-portfolio-hindsight) and the [contextual Shtarkov formula of Liu, Attias and Roy](https://arxiv.org/pdf/2410.03849v1#page=6) are important precedents for Theorem 5. In the latter game the context is visible before predicting an arbitrary outcome distribution. Here a single density must be fixed before the test is known. The supporting-plane argument addresses this order of moves.

[Gill and Massar](https://arxiv.org/pdf/quant-ph/9902063#page=7) give Fisher restrictions and adaptive estimation methods. [Suzuki](https://arxiv.org/pdf/2012.11949v1#page=17) treats optimal local design for qubits. Theorems 6 and 7 concern integration over the comparator space and the effect of adapting the schedule. The comparison uses single-copy measurements and evaluates worst-path prediction against one fixed state. Criteria for [estimating a state from samples](https://arxiv.org/abs/2206.05265) differ.

The comparisons delimit the proposed contributions. They establish no priority. Human review is pending.
