# Two states versus three

Use the interior regime of the theorem. The two-state chain switches symmetrically with probability $q$. Its rewards are $t$ and $-t$.

1. Compute the sum-zero Poisson solution and long-run variance.
2. With $B=1$, what happens to the largest possible variance in this family as $q$ goes to zero?
3. In the three-state construction keep all active transition rows fixed and vary the stationary probability $x$ of the active pair. What changes in the Poisson solution and in the long-run variance?

## Answer key

**1.** The eigenvalue is $1-2q$. Thus $V=f/(2q)$ and $\kappa=t^2(1/q-1)$.

**2.** The norm bound gives $t\le\sqrt{2}q$. Hence $\kappa\le2q(1-q)$, attained for small $q$, which tends to zero.

**3.** For each $x$ the hub sends equal probability to the two active states. This common probability varies with $x$. The reward is still an eigenfunction with the same $\lambda=4a+2q$, so $V=f/\lambda$ stays fixed. The variance $xt^2(2/\lambda-1)$ changes linearly in $x$.
