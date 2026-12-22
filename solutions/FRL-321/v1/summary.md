# Can clipped Gaussian Thompson sampling attain both optimal regret rates?

**Yes.** The clipped Gaussian rule in [FRL-321](../../../questions/FRL-321/v1/) attains both rates with the constant choices $\alpha=4$ and $\rho=1$. The question allows this endpoint of the variance parameter. The same choices work across all numbers of arms, horizons and mean vectors in the stated Gaussian model.

## Two ways to measure good decisions

Imagine choosing repeatedly among $K$ uncertain sources of reward for a total of $T$ choices. Each source produces independent Gaussian rewards of variance one and has an unknown average $\mu_i$. The learner wants to earn as much as it would by always choosing the best source. Write $\Delta_i$ for the difference between that best average and arm $i$'s average. Its expected lost reward is called regret, $R_\mu(T)$.

Two guarantees are especially important. A uniform guarantee should remain meaningful even if the arms have almost identical means and are hard to tell apart. On a fixed instance, a sufficiently patient learner should also have the smallest possible leading coefficient in its long-run regret. The result gives both
$$
R_\mu(T)\le C\left(\sqrt{KT}+\sum_i\Delta_i\right),
$$
$$
\lim_{T\to\infty}\frac{R_\mu(T)}{\log T}=\sum_{i:\Delta_i>0}\frac2{\Delta_i}.
$$
Here $C$ is one absolute constant. The extra gap sum accounts for the initial sample from each arm, even when the mean rewards are arbitrarily far apart.

## Why the original sampling rule works

After initialization, the algorithm draws a Gaussian score around each arm's empirical mean. The variance of this raw Gaussian draw before clipping is exactly $1/n$ after $n$ observations. It also limits each score from above using a confidence bonus based on the horizon, number of arms and that arm’s sample count. It plays the arm with the highest resulting score. The cap controls overoptimistic scores on weak arms. The main difficulty is the reverse direction. An unlucky sequence of rewards on the best arm can depress its scores, making it hard for the learner to try that arm again.

The proof charges low-score choices of any inferior arm to opportunities to choose the best arm. It fixes the reward streams, uses the fresh Gaussian score draws, and bounds the whole conditional expected count. Even a very unlucky reward stream can cause at most $T$ erroneous selections in $T$ rounds. Truncating the bound at $T$ before averaging over reward streams makes those rare cases manageable. When the score threshold stays a fixed positive distance below the best mean, there is also a finite untruncated expectation bound. This preserves the sharper long-run guarantee. The analysis separately controls the probability that clipping itself keeps the best score below the threshold.

[Jin et al.](https://proceedings.mlr.press/v139/jin21d/jin21d.pdf#page=9) posed the question after obtaining both guarantees through a different score distribution. Their Gaussian analysis used inflated score variance or an additional slowly growing factor in the uniform bound. The [proof](manuscript.md) and [worked exercises](exercise.md) explain how the clipped Gaussian rule at $\rho=1$ avoids that tradeoff. The [Lean certificate](lean/Solution.lean) covers both guarantees under independent unit-variance Gaussian rewards, a unique best arm, and fixed initialization and tie priorities. A separate written extension covers the open interval of parameters in the original algorithm. Choosing $\rho=T/(T+1)$ at the start of each run gives both guarantees there as well. Human review is pending.
