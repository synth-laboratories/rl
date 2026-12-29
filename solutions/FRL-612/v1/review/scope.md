# Formal scope of the two privacy experiments

The featured statement is `JointTape.two_experiments_stmt`. It has three conclusions, corresponding to the two-suggestion rule in [§2](../manuscript.md) and its comparison with deterministic potential responses. The probabilities and the signed rewards have been normalized to the unit scale.

## Fixed input

A row specifies two labels and the probability that rounding the scalar input returns a positive sign. The state is the weight on the first suggestion. The function `kernel` averages over the comparison decision, the choice of suggestion and the rounded sign. It also includes the case in which the learner does not run a comparison. The two labels may coincide.

The function `mask` evaluates a test of all the labels except the one at a specified row. It includes an arbitrary prefix and suffix. The theorem proves equality of these expectations for any two replacements at that row and every real-valued test of the remaining list. The cancellation itself is algebraic and holds even for inputs outside the probability range. The probability interpretation uses valid input rows, a starting weight in $(0,1)$ and a step size in $(0,1]$.

## Stochastic input

The list of pairs now gives the probabilities of a positive sign under the two suggestions. Each pair is in $[0,1]^2$. Their difference is half the reward difference. The calculation of the marginal action probability, the state transition averaged over these two conditional response laws, the inverse-weight update and the log-weight bound are checked separately. The recursion for expected regret uses these probabilities. For every $s\ge1$ and list length at most $s^2$, the theorem bounds regret at step size $1/s$ to the better fixed suggestion by $12s$. The second suggestion uses reflection of the state and the two response probabilities. One may take $s=\sqrt T$ for nonempty lists.

The conversion from a general reward to the sign experiment, and the choice of the two extreme suggestions when the parameter is one-dimensional, are in prose. The policies compared here use the time and current menu alone.

## Potential responses

For each time $i$, indexed from zero, take a sequence of probabilities $p_{ij}$ for $0\le j\le i$. The index $j$ counts earlier rows changed from the negative-parameter experiment to the positive one. The hypothesis requires probabilities in $[0,1]$ and the one-sided neighbor inequalities $p_{i,j+1}\le b p_{ij}+d'$ for a factor $b\ge1$ and slack $d'\ge0$. The statement checks the entire chain and sums $(1-p_{ii})+p_{i0}$. This is the mean regret in the two deterministic instances. It is at least $T/8$ when $b^T\le4$ and $T d'\le1/8$. At $b=1,d'=0$ a separate result gives $T$, with equality for a fixed randomized rule. The interpretation of each inequality as a consequence of table privacy and nonanticipation is the reduction in §2.

## Further calculations

The remaining checks include the comparison of event probabilities via a fixed reference law, centering in two directions, an eigenvalue bound for the test, the charge for missing informative choices, and the two normalizations and leverage charge for the weighted regression. These calculations are components of §§3–7. The continuous prior, martingale concentration, determinant argument, full privacy composition, design independence, matrix iteration and the higher-dimensional rate theorems require the written proofs. The same is true of the many-policy extension in §2. The checks do not certify a general minimax result or a claim of priority.
