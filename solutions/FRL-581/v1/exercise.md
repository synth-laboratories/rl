# Count the flips

A chain on the signs flips with probability $q$ independently each step. The reward is its sign and the return state is $+1$.

1. Compute the stationary lag-$k$ covariance and the long-run variance.
2. What is the maximum expected positive wait for a visit to $+1$?
3. If the chain starts at $+1$, flips at steps 1, 3 and 5 and makes five transitions, which cycles enter the estimator? What does it return?

## Answer key

**1.** The stationary mean is zero and the one-step conditional mean multiplies the sign by $1-2q$. The covariance is $(1-2q)^k$, so the variance rate is $1+2\sum_{k\ge1}(1-2q)^k=(1-q)/q$ for $0<q<1$.

**2.** From the negative sign the mean wait is $1/q$. From the positive sign it is $1+q/q=2$. Take the larger.

**3.** Visits are at times 0, 3 and 4. The two complete cycles have lengths 3 and 1, with rewards $-1$ and $1$. The fitted mean is zero and the estimated variance is $2/4=1/2$. The last departure has no completed return.
