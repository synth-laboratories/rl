# What the hidden-path proof checks

The featured proposition is `BatchPath.hidden_path_stmt`. It is a finite testing statement for §3 of the [paper](../manuscript.md). It combines the loss of a wrong decision in the actual path matrix with an information bound on an adaptive binary experiment. The reported decision may depend on all the observations.

## Path and decoder

The input $y$ lists the masses on the $k$ special columns starting at index zero. The remaining mass can go to a spare column. The extra position at the beginning of `line` is $1/k$. The finite maximum `best` reads differences and, at bit one, also the last mass. Its zero floor is redundant for feasible columns, since one displayed payoff is always nonnegative. `path_value` gives the least attainable best-response payoff, with explicit witnesses for either bit and any positive path length. `charge` prices both kinds of decoding error, including the tie. The bound even allows arbitrary real reports along the path.

## Binary experiments

`readout` is expectation on a tree of binary observations, with a possibly different conditional success probability at every history. `bill` sums predictable costs along the tree in expectation. For each point of the finite prior the two true experiments may use different trees. Both are compared with a common tree. There is no assumption of independent outcomes across the tree.

`entropy_step` gives the logarithmic inequality at a single split and `tree_entropy` iterates it. `tree_cost` bounds the logarithmic cost by $8H$ times the expected sum of squared differences in the probabilities, under the comparison law. True probabilities must be interior with $8Hp(1-p)\ge1$. The window used at the designated cell suffices by `observation_window`. An ignored fair coin works at a skipped visit. The one-bit test in `half_test` uses a payoff of $4/3$ on a mistake and $4/5$ on a correct answer. The same comparison experiment is used for both bits, so the two log payoffs sum to a constant. This proves the needed error probability directly.

`hidden_path` requires the average discrepancy times $8H$ to be at most $1/32$. Its conclusion is an average unscaled matrix loss at least $3/(32k^2)$. An example with identical successor probabilities satisfies the discrepancy hypothesis. Different probabilities are also allowed. The prior may include all labels and random seeds when these are finite. Conditioning outside the designated cell, reducing the Markov experiment to such trees and passing beyond finite mixtures are manuscript arguments.

## The cost of an unrevealed entry

`one_slot` and `hidden_cost` bound the expected squared effect of a set of hidden entries. The hypotheses require distinct addresses, an invariant distribution of latent points under relabeling, an unchanged query and a pointwise bound on the effect at a hit. The mass can include the chance of a visit. `uniform_edges` instantiates the symmetry for two independently permuted finite sets of positions with a fixed query. The proof that a batch transcript leaves the necessary suffix unexposed, and its use in (2), are in prose.

`step_loss` performs the one-cell scaling given visitation and continuation bounds. `fraction_tail` gives the probability estimate from a mean fraction of errors. They do not establish the entire Markov reduction. `residual_abs` checks the square-root density estimate (10) used on the upper-bound side. The fixed-game lower bound, the policy designs, the concentration and planning arguments, the uniform batch consequences and the quadratic dependence of the threshold all require the manuscript. No proof of the unrestricted uniform rate is claimed. Human technical review and priority are pending.
