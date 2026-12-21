# A chain can forget its start and still have a concentrated feature

A successor representation describes which states an agent will visit. One way to compress it is to keep a few singular functions of a transition matrix. A practical concern is whether an important function is unusually large at a state the training process rarely samples.

Dubail, Stojanovic and Proutière compare this concentration with a simpler statistic. Look at the probability of reaching each destination after one step, relative to the destination’s stationary probability. Square those ratios, average over destinations using the stationary probabilities, and take the largest row. For a normal transition operator this number bounds a weighted measure of feature concentration after two steps.

**Six states suffice to break the comparison.** In one example the largest squared row norm is 2. The two-step concentration is 2.5. After just three steps every starting point gives exactly the same distribution.

## How to hide a large coordinate

Put very little stationary probability on two states. A first function distinguishes them with opposite signs. A second function lives on the four remaining states. A third splits the chain into two groups of equal probability. One application of the transition operator passes information from the third function to the second and from the second to the first. One more step leaves only the distinction on the rare pair. The next erases it.

As the pair gets rarer, the stationary mean square of the first function shrinks. But a singular function must have unit squared norm under the stationary distribution. To normalize a function supported on this pair, we have to make its two values large. Their squares grow faster than the corresponding singular value shrinks.

The resulting concentration can exceed **any fixed multiple** of the one-step statistic, even with the same six states. This failure also persists at every fixed discount for the shifted successor matrices. A remedy must use more information about the chain or impose more structure. A fast mixing time by itself does not fix the comparison.

[Full argument](manuscript.md) · [Lean proof](lean/Solution.lean) · [Scope review](review/scope.md)
