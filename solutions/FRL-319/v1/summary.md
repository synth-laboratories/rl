# Does nested UCB keep logarithmic regret with three or more hidden arm types?

**No.** A rare first draw can give the learner a group with no best arm and two copies of the same inferior type. On some runs the learner keeps that group for so long that its expected regret grows faster than the square root of time, or even time to the power 0.99. Average regret per pull still tends to zero.

## Why one slow arm matters

Imagine three types paying one dollar, 75 cents and a random reward averaging 50 cents. The learner sees the 75-cent arm and two copies of the 50-cent type. It has to detect the duplicate before it will try a fresh group.

The original algorithm [tests every pair](https://proceedings.mlr.press/v201/kalvit23a/kalvit23a.pdf#page=18) using the same number of observations on each side. That number is the smallest sample count in the group. If an unpopular arm gets just a few more samples as the total budget doubles, the evidence used in every comparison advances just as slowly. Two copies can look different by chance across all those tests. Every pull while they do so misses the dollar arm.

## A prediction and a change to the algorithm

Keep the three means fixed. If both inferior types always pay exactly their means, expected regret grows logarithmically. Let the 50-cent type pay either 25 or 75 cents with equal probabilities. The [written analysis](manuscript.md) predicts the much faster asymptotic growth above and gives its dependence on the reward variance. Rare events can make the effect hard to see at practical budgets.

There is a direct change to try. After the group survives the usual test, check whether the observed separation is also convincing given the total time spent in that group. If it is still doubtful, sample one of the least tried arms. This restores logarithmic expected regret under the original assumptions.

The [Lean certificate](lean/Solution.lean) checks the negative answer using a different three-type example. The variance formula and the guarantee for the modified algorithm are written proofs. Human review is pending.
