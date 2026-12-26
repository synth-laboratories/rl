# FRL-348 · The price of learning every sign

## What the first version established

For $K\ge2$ independent unit-variance Gaussian arms, let $d=\min_i|\mu_i|>0$. FRL-348/v1 proved that the best exponent at each fixed instance is $d^2/2$. A consistent family can attain it throughout one orthant by fixing the favored sign vector in advance. The first version also proved a hypercube ceiling of $2K/(K+1)^2$ and used it to rule out a single consistent family that attains the pointwise optimum everywhere. [FRL-348/v1](https://github.com/synth-laboratories/rl/tree/d8347fef2078cec4c614f9e6da65c0692546fd75/solutions/FRL-348/v1) · [Manuscript §§1–2](manuscript.md#2-a-rule-for-each-orthant)

## The best simultaneous guarantee

The second version proves that $4K/(K+1)^2$ is the optimal worst-instance fraction of the pointwise exponent over all nonzero Gaussian mean vectors. A single rule attains the guarantee across all magnitudes and signs. It samples an arm with the smallest absolute cumulative reward and reports all signs at the budget. The first version proposed this rule for sharpness on the equal-magnitude hypercube. The second gives its exact exponent at every fixed instance by a scalar root. The sharp fraction is $8/9$ for two arms. [FRL-348/v1, §6](https://github.com/synth-laboratories/rl/blob/d8347fef2078cec4c614f9e6da65c0692546fd75/solutions/FRL-348/v1/manuscript.md#6-discussion-and-supplementary-remarks) · [Manuscript §§3–4](manuscript.md#3-the-exponent-of-balancing-absolute-sums)

The Gaussian static benchmark is $1/(2H)$, with $H=\sum_i|\mu_i|^{-2}$. One horizon-dependent rule strictly improves on that rate at every fixed instance by sampling according to $|S_i|/\sqrt{n_i(1-n_i/T)}$. Its optimal worst-instance ratio to the static benchmark is one. The absolute-sum rule reaches the static benchmark at every instance precisely when $K\le17$. [Manuscript §§3.5 and 5](manuscript.md#5-a-rule-that-improves-on-the-static-oracle)

## When the weakest signal can shrink

A risk curve brackets the minimax probability of any wrong sign over $\min_i|\mu_i|\ge b$, with its arguments corresponding to budgets $T$ and $T-K+1$. The upper bound comes from a randomized rule that tracks running absolute maxima using conditional Brownian bridges. The curve gives the exact limiting risk on the scale $b=x/\sqrt T$. When the worst instance may vary with the budget, the optimal normalized exponent equals the simultaneous fraction for $K=2$, falls strictly below it for every $K\ge3$, and is asymptotic to $e^2 K2^{-K}/2$ as $K$ increases. [Manuscript §§6–9](manuscript.md#6-a-discrete-experiment-with-an-exact-optimal-action)

## Evidence

The [verification scope](review/scope.md) describes the 157 Lean theorems, including `AllSigns.sharp_price`, and the arguments in the manuscript for the exact instance exponent and Gaussian risk curve. The [exercise](exercise.md) works through the switching converse. The [literature review](review/literature.md) compares the result with earlier thresholding, allocation and uncertainty-sampling work. Human technical review is pending. Priority remains unestablished.
