# Are ordinary sample means enough after adaptive allocation?

**Yes.** When two Gaussian arms have nearly equal means, the [clipped Neyman rule](../../../questions/FRL-317/v1/) can learn how to divide its samples and still make the final decision by comparing the ordinary averages. It reaches the same local error exponent as an ideal allocation that knows the two variances.

## Why the noisier arm should get more trials

Suppose the standard deviations are one and two. With $T$ observations, splitting the samples evenly gives a variance of $10/T$ for the difference of the averages. Giving the noisier arm twice as many observations reduces it to $9/T$ when the split is integral. A smaller variance means fewer mistakes at the same gap between rewards.

In the adaptive version, start with two observations per arm. Estimate the two variances, keep them inside a known positive interval and use their square roots to choose the next sampling probabilities. The lower limit on these probabilities keeps a misleadingly quiet first pair from shutting an arm out of the experiment.

## The hard part is the rare mistake

Knowing that the sampling fractions eventually approach the right split leaves open how often an unusually poor split causes the wrong recommendation. A small chance of such a split can dominate a much smaller chance of an ordinary estimation error.

The first [proof](manuscript.md) shows that a fixed-size allocation mistake becomes exponentially unlikely. For sufficiently close means it is rarer than the comparison mistakes we need to bound. A separate calculation uses a special property of Gaussian data. Once the final sample counts are given, the means still have the ordinary Gaussian laws for those counts, because assignment uses only variance histories and fresh randomness.

The [Lean certificate](lean/Solution.lean) checks the first argument starting from the Gaussian prefix laws and the conditional sampling rule. The paper’s stronger result compares the error probability directly with the ideal normal tail, uniformly over budgets as the mean gap shrinks. The result assumes fixed clipping bounds and independent Gaussian observations. Human review is pending.
