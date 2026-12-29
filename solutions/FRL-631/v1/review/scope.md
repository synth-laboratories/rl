# Formal scope

## A comparison on a finite policy tree

The named result is `AdaptiveTests.local_certificate`. Fix the decisions on a finite tree, including any dependence on past observations. The object of the comparison is a statistic in $[-1,1]$ on complete paths. One side uses the current reference law. The other side uses the probabilities in the fitted window model. The statement bounds the absolute difference of two values computed by the tree. Choosing the sign of the difference of path masses as the statistic is how one can use such bounds to compare laws.

At an internal node, for each branch there are two continuation distributions on a finite set of full paths, one from the current reference and one after resetting the window. The prefix map sends those paths to short outcomes. Visibility bounds the distance between the two full distributions by $C$ times the distance after this map. The test values for both distributions are the same. These inputs are specific to a fixed continuation policy.

The accuracy conditions concern the first marginal, the joint distribution of the branch and its short outcome in the longer experiment, and the short distribution fitted at each unmarked successor. In particular a bound on joint error is enough even on a branch of very small probability. The local charge uses fitted short distributions or the full penalty two on a marked successor. At a marked node the comparison can stop immediately at cost two for any two values of magnitude at most one.

The tree joins nodes through the reference values after reset. It uses the fitted probabilities to accumulate costs and fitted child values. With $C\ge1$, tolerance $\eta\ge0$ and depth $H$, the bound is $C$ times the accumulated cost plus $6CH\eta$. The mathematical application uses the data and policy tree to supply these local inputs. Neither a prior error bound for the tree nor an assumption of global closeness is needed.

## How long a visible difference can last

The finite theorem `half_contraction` proves the block estimate in §3. Each time has a distribution on nodes and each node carries a conditional distribution on terminal outcomes. The statistic on outcomes is real. The hypotheses are consistency of these laws under averaging, visibility of the remaining mean absolute deviation in the next increment, $C\ge1$, and at least $2^{19}C^2$ steps. The conclusion bounds the average square root of the last conditional deviation by half the initial square root. The terminal law can be finer than the last experiment. The proof also treats zero initial deviation.

The Lean argument uses the same clipped quadratic as the manuscript. It tests a slope displaced by $1/(48C)$ in the direction of the increment inside the central interval. This gives a different numerical estimate with the same block length. The likelihood identities show how to supply visibility from two comparisons under the same policy. The application to an entire sequence of blocks and adaptive choices of future experiments uses the manuscript.

The result `coverage_price` bounds the weighted sum of ratios for a finite table with positive weights, nonnegative entries and positive diagonal. The column bound means that every set of more than $d$ columns is linearly dependent. The proof moves the weights of a stochastic matrix along a dependence until a column disappears, preserving all row sums and keeping the trace from decreasing. The manuscript explains how to select the tests and obtain the rank hypothesis.

## Limits of the formalization

The finite rectangle argument concerns pairs of bit strings. Every disjoint pair must be covered and no rectangle may contain a pair intersecting in exactly one position. A counting argument gives $3^n\le s\,2^n$ for $s$ rectangles. The manuscript supplies the link to possible observations of a system and its latent realizations.

The construction of the learner from episodes, the conditional laws for all policies at once, concentration and exploration under changing policies, the computational reductions and the asymptotic comparisons are manuscript arguments. Related finite inequalities and examples in the file do not establish those theorems end to end. General runtime exclusions depend on the hypotheses stated in §§9 and 12. Human review and priority are pending.
