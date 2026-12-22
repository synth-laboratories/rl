# Does full-count Maillard sampling attain optimal regret for exponential rewards?

**No.** The equality in [the question](../../../questions/FRL-320/v1/) fails for every two-arm exponential bandit with distinct positive means. The expected regret is logarithmic in the horizon, with a strictly larger leading coefficient than the information bound.

## How an unlucky start becomes costly

Suppose the better arm has mean $a$ and the weaker arm has mean $b$, with $a>b>0$. The learner draws each arm once and then computes the divergence of each arm’s sample mean from the largest sample mean. An arm with count $n$ and divergence $D$ receives weight $e^{-nD}$, and the learner draws an arm in proportion to its weight.

If the better arm gets an extremely small first reward, its probability of being sampled again is roughly proportional to that reward while the weaker arm's empirical mean stays near $b$. A first reward of order $1/M$ can trap the learner on the weaker arm for $M$ more pulls. Such a small observation occurs with probability of order $1/M$. Summing these probabilities up to the horizon yields a logarithmic contribution to the expected count. Further short prefixes of the better arm's rewards give additional contributions.

## The exact coefficient

Write $\rho=b/a$ and $d=\rho-1-\log\rho$. The information coefficient of expected regret is $(a-b)/d$. The exact limit for this rule is
$$
\lim_{T\to\infty}\frac{R(T)}{\log T}=(a-b)\left[\frac1d+\sum_{n\ge1}\frac{n^ne^{-n}}{n!}\rho^n\right].
$$
Every term in the convergent series is positive. The term indexed by $n$ comes from long waits when the better arm has been drawn exactly $n$ times. The ordinary information contribution survives even after the waits at any fixed finite set of such counts are removed. This explains how the rare runs add to the usual cost of learning which arm is better.

[Qin, Jun and Zhang](https://arxiv.org/pdf/2502.14379v3#page=34) identified the small-reward singularity in their analysis. The [proof](manuscript.md) connects it to the actual sampling process. The [worked exercises](exercise.md) trace the extra cost from the probability of an unlucky start to the exact coefficient. The [Lean certificate](lean/Solution.lean) establishes the strict excess over the information coefficient for two arms. The exact series and matching upper bound are additional written results. Human review is pending.
