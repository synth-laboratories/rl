# How can a bounded trace still lead to divergent prediction?

In the first example from [the paper](manuscript.md), the state is a sign $s\in\{-1,1\}$ and a bit $b\in\{0,1\}$. Each of the four actions names its next state. Every reward is zero. The behavior chooses uniformly among these actions. For the target, the sign flips with probability $a=u^2/16$ and the new bit independently equals one with probability $3/4$, where $u=(1-\beta)/4$. The feature is $x(s,b)=s(1+ub)$. The learner estimates average reward $j$ and differential value $\theta x(s)$, with trace $F_0=1$ and $F_{t+1}=1+\beta\rho_tF_t$.

## Questions

1. Set $\beta=1/2$. Starting from $(1,0)$, compute the four target action probabilities in the order $(1,0),(1,1),(-1,0),(-1,1)$. Find the importance ratios for the second and third actions. Under stationary behavior, the exact trace-weighted expectation of a state function $g$ at time $n$ is
   $$
   \mathbb E_\mu[F_n g(S_n)]=d_\mu g+\frac{\beta(1-\beta^n)}{1-\beta}\,d_\pi g,
   $$
   where $d_\mu$ is uniform, $d_\pi$ has fair sign and bit-one probability $3/4$, and $dg$ denotes the expectation of $g$ under $d$. Compute the total mass and normalized bit-one probability of this weighted law at $n=2$ and in the limit.
2. Continue with $\beta=1/2$, and let $p$ be the limiting normalized bit-one probability from Question 1. Find the normalized weighted expectation of $x(S_t)^2$ and of $x(S_t)x(S_{t+1})$, including the importance ratio for the current action to evaluate the next state under the target. Compute the exact lower diagonal entry $\lambda$ of the limiting matrix $B_\beta$, which is the difference between these two expectations divided by $1-\beta$. If $\eta=1/2$, $\alpha=1/4$ and we repeatedly apply the limiting mean map to $(0,1)$, what are the estimates after $n$ applications?
3. Now use the second example in the paper, which has shared sign-flip probability $u^2/16$, behavior bit-one probability $1/2$ and target bit-one probability $1/2+e$. Set $\beta=1/2$, $\varepsilon=1/2$ and $\eta=1/1024$, using $e=\min\{(1-\beta)/4,\varepsilon/4\}$, $u=(1-\beta)e$ and feature $x(s,b)=Ls(1+ub)$ with $L=2\sqrt{\eta}/u$. Compute $e,u,L$, the two possible importance ratios and a uniform upper bound on the trace. If $S_0=(1,0)$, $(j_0,\theta_0)=(0,1)$ and the first sampled action selects $(1,1)$, compute $(j_1,\theta_1)$ and the exact determinant of that step's linear update in terms of its step size $\alpha_0$.
4. In the sampled example, the average of $W_t=\rho_t F_t[x(S_t)(x(S_{t+1})-x(S_t))-\eta]$ tends almost surely to a positive constant $c$. Take a positive, deterministic, nonincreasing step schedule with $A_n=\sum_{t<n}\alpha_t\to\infty$. With $X=L(1+u)$, $M=2(1+2e)/(1-\beta)$ and $K=M(\eta+X)(1+2X)$, its checked upper step bound is $\min\{1,1/(2K),c/(2K^2)\}$. Let $P_n$ be the actual product of update matrices. The proof obtains $\liminf_n\log\det(P_n)/A_n\ge c/2$. Fix $0<q<g<c/4$. Find an eventual upper bound on the area of all initial pairs $z$ such that $\|P_nz\|_\infty\le\exp(q A_n)$. Why does summing these areas at the first crossings of integer levels of $A_n$ give the required almost-everywhere conclusion, even for very slowly growing $A_n$? How does the theorem apply to a sufficiently small harmonic schedule $\alpha_t=h/(t+1)$? Does it imply growth from $(0,0)$?

## Worked answers

**1.** We have $u=1/8$ and $a=1/1024$. Retaining the sign has probability $1023/1024$ and flipping it has probability $1/1024$. Multiplying each by the corresponding bit probability gives
$$
\left(\frac{1023}{4096},\frac{3069}{4096},\frac{1}{4096},\frac{3}{4096}\right).
$$
These entries sum to one. Because the behavior probability of each action is $1/4$, the importance ratios for the second and third actions are $3069/1024$ and $1/1024$. At $n=2$ the coefficient of $d_\pi$ in the weighted law is $3/4$, so its total mass is $1+3/4=7/4$. Taking $g(s,b)=b$, the weighted expectation is $1/2+(3/4)(3/4)=17/16$. The bit-one probability after normalization is $(17/16)/(7/4)=17/28$. In the limit the coefficient of $d_\pi$ tends to one, the mass tends to two, and the bit-one probability tends to $p=(1/2+3/4)/2=5/8$. The trace retains some weight on the behavior distribution even in the limit.

**2.** The squared feature depends only on the bit. Its normalized weighted expectation is
$$
(1-p)+p(1+u)^2=1+p(2u+u^2)=\frac{597}{512}.
$$
The sign product of consecutive states is $1$ if the target retains the sign and $-1$ otherwise. It has expectation $1-2a$. The current and new bit factors have expectations $1+pu$ and $1+3u/4$, respectively. The additional current action ratio changes the transition inside the expectation to the target distribution, yielding
$$
(1+pu)(1-2a)(1+3u/4)
=\frac{69}{64}\frac{511}{512}\frac{35}{32}
=\frac{1234065}{1048576}.
$$
The difference is $D=-11409/1048576$. Since the trace's unnormalized limiting mass is $1/(1-\beta)$, the second entry is $\lambda=D/(1-\beta)=-11409/524288$. The two off-diagonal entries vanish because the weighted sign is fair and changing every sign leaves the transition probabilities invariant. The reward-rate eigenvalue is $\eta/(1-\beta)=1$. Applying the mean map repeatedly with $\alpha=1/4$ gives
$$
(j,\theta)=\left(0,\left(1+\frac{11409}{2097152}\right)^n\right).
$$
The feature weight grows without bound in this mean calculation even though the rewards all vanish.

**3.** The parameter choices give $e=1/8$, $u=1/16$ and $L=1$. The sign transitions are the same for both policies, so the importance ratio is $5/4$ if the new bit is one and $3/4$ if it is zero. In particular $\beta\rho_t\le5/8$. The uniform bound $F_t\le4=2/(1-\beta)$ follows from $F_0=1$ and $1+(5/8)4\le4$.

On the specified first transition the current feature is $1$ and the next feature is $17/16$. With $\rho_0=5/4$ and $F_0=1$, the differential error is $\delta_0=1/16$. Substituting directly into the two simultaneous corrections gives
$$
(j_1,\theta_1)=\left(\frac{5\alpha_0}{65536},\ 1+\frac{5\alpha_0}{64}\right).
$$
The first linear update is the identity plus a rank-one matrix, since it adds a scalar error times a fixed vector to the old estimate. Its determinant is
$$
1+\alpha_0\rho_0 F_0[x(S_0)(x(S_1)-x(S_0))-\eta]
=1+\frac{315\alpha_0}{4096}.
$$
This particular observation expands area, and other observations can contract it. The online theorem controls the cumulative product along a random trajectory.

**4.** For a fixed sampled trajectory on which the determinant bound holds, eventually $\det(P_n)\ge\exp(2gA_n)>0$. The square of pairs after the update whose maximum norm is at most $\exp(q A_n)$ has area $4\exp(2q A_n)$. The inverse linear map changes its area by a factor $1/\det(P_n)$. Thus the area of the corresponding initial pairs is bounded by
$$
4\exp[-2(g-q)A_n].
$$
Even if the series of these bounds over all $n$ diverges, we can use the first index $n_m$ such that $A_{n_m}\ge m$. At these indices the bounds are at most $4\exp[-2(g-q)m]$, which form a summable geometric series. The first Borel–Cantelli lemma says that almost every initial pair belongs to only finitely many of the bad sets. The proof transfers the bounds to intermediate times using the fact that a step can increase the norm by a factor of at most $\exp(K\alpha_t)$. The step cap is at most one, so the next integer crossing lies less than two units ahead in accumulated step size. Across that gap the norm can increase by a factor of at most $\exp(2K)$. Comparing each time to its next crossing and taking a slightly smaller exponent gives the eventual lower bound at all times. Integrating over sampled trajectories then yields the probability-one conclusion for almost every **fixed** initial pair chosen before sampling.

For the harmonic schedule $A_n=h\log n+O(1)$, and the vanishing steps improve the norm's lower log-growth bound in $A_n$ from $c/4$ to $c/2$. In particular, for every exponent $0<k<hc/2$, the norm is eventually at least $n^k$, almost surely for almost every fixed initialization. The combined squared reward-rate and target-stationary value prediction error is eventually at least $n^k$ for every $0<k<hc$. The zero pair is a special exception because its prediction error is zero at every step and both updates always vanish. For each fixed schedule the conclusion permits an exceptional set of initial pairs of area zero.
