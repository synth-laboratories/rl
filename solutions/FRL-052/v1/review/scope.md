# What the formal proof covers

**Yes.** The [FRL-052 bound](../../../../questions/FRL-052/v1/) follows in a finite linear game once the sample passes the stated tests. The formal proof works with a specific data set and real arithmetic. The [paper](../manuscript.md) shows that the tests hold with high probability.

## Definitions and assumptions

[Lines 17–91](../lean/Solution.lean#L17-L91) specify a game, an optimal value satisfying the Bellman equations, the flow of state probabilities under logging, an observed sample, the chosen maximizing actions, clipped values and the true returns of those actions. The logging law can put zero mass on individual actions. The optimal value is between zero and a supplied bound $B$. Time starts at zero.

[Lines 96–157](../lean/Solution.lean#L96-L157) give tests on weighted regressions. [Lines 163–244](../lean/Solution.lean#L163-L244) give the more specific assumptions for least squares. The matrix called $L$ there is the inverse empirical second moment, represented by its reproduction identity and its row norm bound. It has a different role from the logarithm $L$ in the paper. The feature coefficients for the transition probabilities may be signed. The formal variable $t$ represents the square root of the logarithm divided by sample size, with both quantities inside the square root.

## Eight checked statements

- [Variance budget](../lean/Solution.lean#L283-L306). Summing the one-step conditional variances under the logging law costs at most $B^2$.
- [Linear reproduction](../lean/Solution.lean#L330-L338). Weights that reproduce each feature reproduce a linear backup.
- [Adaptive error](../lean/Solution.lean#L384-L408). A centered comparison on a finite set extends to a fitted continuation using the sum of the absolute weights.
- [Control](../lean/Solution.lean#L495-L518). The sum of the regression errors controls the selected policy's true loss.
- [Combined bound](../lean/Solution.lean#L519-L545). The variance budget and the uniform regression tests imply the leading bound.
- [Weight bound](../lean/Solution.lean#L546-L582). The sum of the squared weights in a unit direction is at most $2m/N$.
- [Optimal continuation](../lean/Solution.lean#L644-L706). Summing coordinate variances before applying the inverse design yields the bound on the fixed continuation.
- [Scalar tests to loss](../lean/Solution.lean#L707-L763). Coordinate tests, tests on finitely many directions and functions, the design assumptions and the scale inequalities imply loss at most $16mB\sqrt H\,t$ at every initial state.

[The closing checks](../lean/Solution.lean#L768-L784) compare all eight declarations against their stated types and report axiom dependencies.

## Boundaries of the check

The manuscript proves invertibility with high probability, constructs the nets, derives the scalar tests from concentration and verifies the sample threshold. It also treats the lower bound in §7, including the comparison of reward schedules. None of those sampling arguments is formalized. Human review remains pending.
