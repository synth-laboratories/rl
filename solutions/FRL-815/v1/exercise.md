# Exercise · When water filling forgets a direction

## Setup

Let $X_t=\mathbb E[\theta_t\mid H_t]$ be a Gaussian filtered mean with covariance $V_t$. The per-time error of the relaxed rate-distortion problem is the Kalman error plus the sum of the residual variances $\min(\lambda,c_t)$ over the eigenvalues $\lambda$ of $V_t$. For positive budget and nonzero $V_t$, the water level $c_t$ satisfies
$$
\sum_{\lambda>c_t}\log(\lambda/c_t)=2B .
$$
The benchmark precision on a mode of positive variance is $(1/c_t-1/\lambda)_+$, with zero precision on zero-variance modes. All information in this exercise uses nats.

An incremental learner updates from $S_t$ and $Y_{t+1}$ and pays $I(S_t;H_t)\le B$ at every time. Its noise transport is governed by the filtered-mean transition $K_t$ holding $Y_{t+1}$ fixed. Information budget, number of memory states and amount of new information acquired in an update are distinct quantities in this model. [Manuscript, Sections 1–2](manuscript.md)

## Questions

1. Let $J_t=\operatorname{diag}(j,0)$ and $J_{t+1}=\operatorname{diag}(j',0)$ with $j,j'>0$. Suppose $V_t$ is positive definite and the first row of $K_t$ is $(p,q)$. Find the exact benchmark equality condition at this transition. How does it change when $\operatorname{range}V_t=\operatorname{span}\{e_1\}$?
2. Take the two-time model $X_1=(U_1,V_1',0)$ and $X_2=(U_2,V_2',4V_1')$, where all four Gaussian variables are independent and the $U$ and $V'$ variances are $4$ and $1$. At time two the learner receives only the fresh observation of the first two latent coordinates, independent of the first variables and of the previous memory. For $0<B\le(\log2)/2$, compute the relaxed cost above the Kalman terms, the exact incremental cost above those terms and their difference.
3. Let $H_t=(Y_1,u_1,\ldots,u_{t-1},Y_t)$ in active control. Derive the conditional information allowance for an action generated from a memory with $I(S_t;H_t)\le B$. Which term vanishes when consecutive actions are independent of their entire past? Does this identity by itself imply a strict cost difference?

## Worked answers

**1. The support test.** For a vector $(x_1,x_2)$ in the support, the criterion is $j'(px_1+qx_2)^2\le jx_1^2$. Full support allows $(x_1,x_2)=(0,1)$, forcing $q=0$. The remaining condition is $j'p^2\le j$. On support $\operatorname{span}\{e_1\}$ only the condition on $p$ remains. The contraction on the represented direction multiplies the old measurement by $\sqrt{j'/j}\,p$, whose absolute value is at most one. Independent Gaussian noise supplies the missing variance. Lean's `Retained.support_factor` certifies the support factorization in finite-dimensional Hilbert space. The manuscript constructs the actual stochastic memory.

**2. The best information to retain.** Put $z=e^{-2B}$. The top variance at time one is $4$ and at time two is $16$. The budget range gives $z\ge1/2$, so only the top mode is active in each relaxed solution and the total residual cost is $(4z+1)+(5+16z)$. The incremental learner can store a rate-$B$ Gaussian measurement of $V'_1$ and keep it unchanged. Its total residual cost is $(4+z)+(5+16z)$.

To prove optimality, write $i=I(S_1;V'_1)$ and $j=I(S_2;V'_1)$. Data processing through the independent fresh observation gives $j\le i$. With $x=B-i$ and $y=B-j$, independence and the chain rule leave at most $x$ nats for $U_1$ and $y$ for $(U_2,V'_2)$. The scalar and two-mode Gaussian bounds then give excess over the proposed incremental learner at least
$$
z(e^{2x}-1)+16z(e^{2y}-1)+4(e^{-2x}-1)+4(e^{-2y}-1).
$$
Using $e^w\ge1+w$ and $0\le x\le y$, this is at least $-7x+8y\ge0$. The gap is exactly $3(1-e^{-2B})$, or $3/2$ at the upper endpoint. Lean's `Retained.early_storage` certifies the displayed exponential comparison. The information-budget argument is in the manuscript.

**3. Charging action history.** Since $u_t$ is produced from $S_t$, data processing gives $I(u_t;H_t)\le B$. The chain rule and the inclusion of $u^{t-1}$ in $H_t$ give
$$
I(H_t;u_t\mid u^{t-1})=I(H_t;u_t)-I(u^{t-1};u_t)\le B-I(u^{t-1};u_t).
$$
The subtracted term vanishes exactly when $u_t$ is independent of $u^{t-1}$. In a fully observed plant the conditional term is $I(x^t;u_t\mid u^{t-1})$. A strict cost difference also needs a converse for learners near the relaxed optimum. Theorem 11 proves that, with positive scalar action cost in its specified regime, near equality would force consecutive actions to be independent and the Gaussian residual variance to be too small for the plant dynamics. Lean's `Retained.price_obstruction` checks the resulting inner-product contradiction under the stated premises. The limiting probability argument is in the manuscript.
