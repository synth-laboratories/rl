# What is the exact regret-tail exponent for bounded nonparametric bandits?

**Yes.** The formula in [the question](../../../questions/FRL-318/v1/) holds. To calculate the exponent you need the reward distribution of the better arm and only the mean of the weaker arm.

## Why the better arm matters

Suppose the better arm gets an unlucky start. The learner may spend a long time pulling the other arm before giving the first another chance. How often can this happen? Let $X$ be one payoff of the better arm, scaled to $[0,1]$, and let $a$ be the weaker arm’s mean. Compare each shortfall from the maximum payoff to the average shortfall of the weaker arm.

If $X$ can fall below $a$, there is exactly one $c>1$ with
$$
\mathbb E\left[\left(\frac{1-X}{1-a}\right)^c\right]=1.
$$
At large horizons, the probability of more than $x$ pulls of the weaker arm is within constant factors of $(x\log x)^{-c}$ across the full threshold range in the question. If the better arm never pays less than $a$, this probability falls faster than every fixed power of $1/x$.

## Why the distinction matters

Averages can hide the difference. In the [worked example](exercise.md) two reward laws have the same mean and variance. Both yield logarithmic expected regret. Under one, the expected cube of pseudo-regret grows like the cube of a logarithm. Under the other, it grows as a power of the horizon divided by a power of its logarithm.

[Honda and Takemura](https://www.jmlr.org/papers/volume16/honda15a/honda15a.pdf#page=17) introduced this moment exponent in a fixed-sample deviation upper bound. The [proof](manuscript.md) connects it to the adaptive sampling rule. The [Lean certificate](lean/Solution.lean) covers two arms. The results about several arms and moments of regret are written arguments. Human review is pending.
