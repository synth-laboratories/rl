# Two diagnostics across repeated training runs

Use the two-state example in the proof, with the average taken over $T$ iterates and step coefficient $1/4$. Write $X_T=\sqrt T(\bar\theta_T-\theta^\star)$ and let $\varphi$ denote the standard normal density.

1. Why is the lag term nonzero when the states are independent?
2. At power $3/4$, what is the leading coefficient of $\Pr(X_T\le0)-1/2$?
3. What is the coefficient of the probability error on $[-\sqrt\Lambda,\sqrt\Lambda]$? How would the leading error on that interval change if $T$ increased sixteenfold?

## Answer key

**1.** The pairs share a sign $U_t$. The coefficients of that sign in $B_{t+1}$ and $\xi_t$ are $-9/32$ and $9/44$. All other products average to zero, yielding $-81/1408$.

**2.** At zero the covariance contribution vanishes. The coefficient multiplying $T^{-1/4}$ is $81\varphi(0)/(32\sqrt{58})$, which is positive.

**3.** Subtract the lower half-line coefficient at $-1$ from the one at $1$ in standardized units. For the closed interval take the left limit at $-1$. The uniform remainder and continuity of the Gaussian terms give the same leading coefficient as the value at $-1$. The mean contributions cancel, leaving $-(64/11)\varphi(1)$. Multiplying the step count by sixteen halves the leading error.
