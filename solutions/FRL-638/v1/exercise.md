# What disappeared at time one?

Let $B,W^1,\dots,W^N$ be independent standard Brownian motions. Until time one, the observed positions are $X^i_t=B_t+W^i_t$, all starting at zero. Set
$$
 C=B_{1/2}-\tfrac12 B_1,\quad
 \bar X_t=N^{-1}\sum_i X^i_t,\quad
 C_N=\bar X_{1/2}-\tfrac12\bar X_1.
$$

1. Compute $\operatorname{Var}(C)$ and $\mathbb E(C-C_N)^2$. Is $C$ independent of the whole vector of time-one positions?
2. After time one a population decision $A_N$ is computed from those positions and fresh independent noise. Can the joint law of $(C_N,A_N)$ converge to that of $(C,\operatorname{sign} C)$?
3. Suppose instead that the population retained the observation $\bar X_{1/2}$. What can it do?

## Answer key

1. Express $C$ as half the difference between two independent increments of variance $1/2$. Its variance is $1/4$. The error $C_N-C$ averages $N$ independent copies of $C$ built from the private motions, so its second moment is $1/(4N)$. For every $i$, $\operatorname{Cov}(C,X^i_1)=1/2-1/2=0$. Joint normality makes $C$ independent of the entire vector.
2. It cannot. The replacement of $C_N$ by $C$ makes a vanishing difference in probability. Yet $C$ and $A_N$ are independent for every $N$, and the product property passes to any joint weak limit. The proposed pair is dependent.
3. Use the sign of $C_N$. Since $C_N$ converges to $C$ in probability and $C$ has no atom at zero, this decision agrees with the desired sign with probability tending to one.

The example in §5 of the manuscript converts this distinction into a difference between attainable equilibrium laws.
