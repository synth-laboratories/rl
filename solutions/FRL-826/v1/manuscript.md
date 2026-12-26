# What is a group worth in verifiable-reward policy optimization?

The answer depends on what is independent. For a single prompt, an additional response can be just as useful as one in a new batch. With heterogeneous prompts, the worst case can lose **the entire factor of group size**, even when all responses use independent random seeds. With dependent groups there is a second obstruction in the other direction. These distinctions persist for arbitrary weighting, memory and computation.

This paper gives a minimax result for the stationarity criterion in [FRL-826](../../../questions/FRL-826/v1/), an exact finite-sample comparison of sequence corrections and separate global results for the clipped, whitened update with no KL penalty. The minimax algorithm is allowed to change the update. Its guarantee does not transfer automatically to the named algorithms.

## 1. The experiment and the exponents

Take a known differentiable autoregressive policy on Euclidean space, with fixed finite vocabulary, positive common support, at most $T$ active tokens and globally $L$-Lipschitz **log** gradients at each token, $L>0$. Stopped paths can be padded. A fixed unknown verifier pays $r(x,y)\in[0,1]$. The target is $J(\theta)=\mathbb E_{x\sim p, y\sim\pi_\theta}r(x,y)$. An algorithm sees prompts, complete responses and rewards. It can evaluate its policy at any parameters, revisit all samples and take any updates, including non-ratio updates. Only the returns on sampled paths are supplied. The lower bounds even allow a known prompt law. Free access to the whole reward table would be a different problem.

At each of $N$ times the learner sets $\theta_n$ before seeing the batch. It gets $B$ occurrences of prompts, with $G\ge2$ independent responses per occurrence conditional on the prompts, ages and past. Responses use the snapshot $\theta_{n-\tau_{nb}}$, with integer $0\le\tau_{nb}\le n-1$. Consider fresh iid prompts conditional on the ages and past. Ages may be dependent or predictable subject to

$$
\mathbb E[\tau_{nb}^4\mid\text{past before the batch}]\le \tau_4.
$$

The past includes the current decision. This is delay of the sampling policy, as in [He et al., §2](https://arxiv.org/pdf/2610.01896v1#page=3), with explicit conditions on prompt admission and tails. It includes bounded delays. The independence and conditional moment conditions are substantive. The theorem does not assume a bound on realized likelihood ratios or a lower bound on token probabilities.

Write $M=NBG$, $D=1+\tau_4^{1/4}$. For each row define $b$ by the table. The minimax loss is the infimum over the algorithms above of the worst-case expectation of $N^{-1}\sum_{n=1}^N\|\nabla J(\theta_n)\|^2$, with arbitrary dimension. Initialization can be specified in advance.

| Prompt law | Conditional dependence across groups | $b$ |
| --- | --- | --- |
| Arbitrary | Independent groups | $B$ |
| Single prompt | Independent groups | $BG$ |
| Arbitrary | Unrestricted | $\min(B,G)$ |
| Single prompt | Unrestricted | $G$ |

**Theorem 1.** For every row the minimax loss lies between
$$
\frac{c LT}{\log^k(2+M)}\,R
\quad\text{and}\quad C LT\,R,\qquad
R=\min\left\{1,\frac{D}{N}+(Nb)^{-2/3}\right\}.
$$
The upper bound holds for every $T$. The lower bound holds for $T\ge C_0\log^3(2+M)$, with absolute finite $k,C_0$. Upper constants can depend on the fixed vocabulary size. The lower instances use just two tokens in the alphabet, probabilities in $[1/4,3/4]$, fixed length and deterministic binary verification. The loss is for the gradient of the unscaled expected reward. Counting $T^{-1}\nabla J$ instead would divide both bounds by $T^2$.

For example, in the first row the expression at fixed rollout budget is $D BG/M+(G/M)^{2/3}$ before truncation. In the second row its sampling term is $M^{-2/3}$. Thus one cannot read off the minimax power from a variance calculation for a single update. [Pang et al., pp. 5–6](https://arxiv.org/pdf/2508.02833v8#page=5) permit dependence across groups, with fresh data each inner iteration. Their fixed $K$ fresh iterations with the old snapshot fit the bounded-delay upper bound with $NK$ times and delay at most $K-1$. Our synchronous sampling lower bound also works with that refresh rule, as explained below. Reprocessing a fixed group does not multiply the number of observations.

## 2. Two evaluations per group

Use coordinates $u=\sqrt{LT}\,\theta$ until the end of the upper bound. Write $P_u$ for the response law given a prompt, $S_u=\nabla_u\log P_u$. The full log score is 1-Lipschitz. Uniformly over prompts and policies, $\mathbb E_u\|S_u\|^4\le C$. To see this, the smooth lower Taylor bound on a single log probability $\log p$ and its upper bound zero imply $\|s\|^2\le(2/T)\log(1/p)$ for the token score. Hence conditional second and fourth moments are at most $C/T,C/T^2$ by finite vocabulary. The score increments have conditional mean zero. Squaring the running norm gives second moment at most $C$ and expanding $\|z+s\|^4$ conditionally adds at most $C(\|z\|^2/T+1/T^2)$ to $\|z\|^4$ by Young's inequality. This proves the claim. Also $\|\nabla J\|$ and its Lipschitz constant are bounded in these coordinates. Indeed the path derivative of $P_uS_u$ in a unit direction has norm at most $P_u(1+\|S_u\|^2)$ almost everywhere along the line. Integrate first on each finite response space, then over prompts.

For $h$ arbitrary, summing the exponential of the lower Taylor bound for $\log P_{u+h}$ gives
$$
\mathbb E_u e^{h\cdot S_u}\le e^{\|h\|^2/2}.
$$
Write $w=P_v/P_u$. For $q\ge1$,
$\mathbb E_v w^q\le\exp((q+q^2)\|v-u\|^2/2)$ by the same lower bound at $v$. We will use higher score moments here. For every fixed even $j$, the token $j$-th absolute moment is at most $C_j T^{-j/2}$ by the same finite-sum argument. Expanding $\|z+s\|^j$, the linear term again disappears and the remaining increment is bounded by $C_j(1+\|z\|^{j-2})/T$ in conditional expectation. Induction gives the eighth moment bound.

For a fresh group sampled at $u$, evaluate at $v$ the mean over disjoint pairs $i,j$ of
$$
\frac{r_i-r_j}{2}\left(w_i S_v(y_i)-w_j S_v(y_j)\right).
$$
Discard a possible odd response. Each pair has conditional expectation $\nabla J_x(v)$ for that prompt since $\mathbb E_u w S_v=0$. For $\|v-u\|\le1$ the pair has bounded second moment and its difference from the evaluation at $u$ has second moment at most $C\|v-u\|^2$. Indeed along the segment the derivative of $w S_v$ in a unit direction has norm at most $w(1+\|S_v\|^2)$. Its squared expectation under $u$ is bounded by Cauchy–Schwarz under $v$ using the preceding two moments. Integrate and use Jensen. No normalization by a random spread is used.

Denote the batch estimate by $g(v)$. For the estimate and for the difference, the centered second moments are at most $C/b$ and $C\|v-u\|^2/b$, respectively. Condition on prompts first. The conditional residual has variance $O(1/G)$ per group, divided again by $B$ for independent groups. With arbitrary dependence Jensen still gives $O(1/G)$. The prompt means have variance $O(1/B)$ or zero in the single-prompt case. The difference calculation carries the same squared displacement throughout.

## 3. Tracking and waiting

First suppose we have $H$ successive on-policy updates with the preceding two moment bounds using effective size $s\ge1$. Use a projected version of the [STORM recursion](https://arxiv.org/abs/1905.10018). Project the estimator, never the parameters. Let $P$ now denote projection onto a fixed origin-centered ball containing every gradient, $v_0=0$, $u_0=u_1$. With a fresh coupled evaluation at $(u_i,u_{i-1})$, set
$$
v_i=P\left[g_i(u_i)+(1-a_i)(v_{i-1}-g_i(u_{i-1}))\right],\qquad
u_{i+1}=u_i+\eta v_i.
$$
Take $\eta=c\min(1,s^{2/3}H^{-1/3})$, $a=\lambda\eta^2/s$, $a_i=\max(a,1/i)$, first choosing a sufficiently large constant $\lambda$ and then $c$ small so $a\le1$, all steps have length at most 1 and the smooth ascent bound below holds. For $e_i=\mathbb E\|v_i-\nabla J(u_i)\|^2$ the conditional zero means, projection and the two variance bounds give
$$
e_i\le(1-a_i)^2 e_{i-1}+(C/s)\left(\eta^2\mathbb E\|v_{i-1}\|^2+a_i^2\right).
$$
The total multiplier of an input at $i$ through time $H$ is bounded by $\sum_{j=i}^\infty(i/j)^2\le 2i$ and by $1/a$. Thus
$$
\sum_{i=1}^H e_i\le (C/\lambda)\sum_{i=1}^H\mathbb E\|v_i\|^2+
(C/s)(1+\log H+Ha).
$$
Smooth ascent gives an expected increase of at least $\eta(\mathbb E\|\nabla J(u_i)\|^2/2+\mathbb E\|v_i\|^2/4-e_i/2)$. Absorb the estimator norm, sum and use the unit reward range. The mean squared gradient is at most
$$
C\left(\frac1{H\eta}+\frac{1+\log H}{Hs}+\frac{\eta^2}{s^2}\right)
\le C\big(H^{-1}+(Hs)^{-2/3}\big).
$$

An explicit alternative schedule used for the finite algebraic certificate is as follows. Increase $A\ge1$ to dominate the variance constant $C$ and absorb the fixed smoothness and radius constraints. Put $q^3=Hs$, $\eta=s/[4A(s+q)]$, $w=s/(4A\eta^2)$ and $a_i=1/\min(w,i)$. For $i\ge2$,
$$
(2/a_i)(1-a_i)^2\le 2/a_{i-1}-1
$$
by $a_i\le1/2$ and $1/a_i-1/a_{i-1}\le1$. Charge the error to potential $(2/a_i-1)e_i$, with zero initial error term since $a_1=1$. The squared-velocity coefficient is $2w(A/s)\eta^2=1/2$. The same absorption yields
$$
\sum_i\mathbb E\|\nabla J(u_i)\|^2\le 2/\eta+(2A/s)\left(H/w+\sum_{i=1}^H1/i\right)\le 16A(1+H/q^2).
$$
For the last inequality use $H/w\le q$ and $(\sum_{i=1}^H1/i)^3\le13H$ by induction, expanding first the square using the linear bound and then the cube using the square bound $3H$.

For random ages take $l=\lceil 2D\rceil$. Hold each iterate for $l$ arrivals, then until $l$ qualifying batches have arrived. A batch qualifies when at least $\lceil B/2\rceil$ ages are at most $l$. Use the first that many good groups by index, regardless of prompt or response. Their behavior policy is exactly the current one. By Markov's inequality twice, conditionally at each trial the rejection probability is at most $2\tau_4/l^4\le1/8$. The expected block length conditional at its start is at most $3l$. After conditioning on history and the current ages, accepted residuals have zero mean and the stated variance bounds up to constants. Summing over successive acceptances uses orthogonality of martingale differences, without conditioning on future acceptance times. Hence block averages work with $s=lb$.

For accounting extend beyond the budget by fresh zero-age batches if necessary. The first $H=\lceil N/l\rceil$ blocks cover all $N$ times. Weighting each block's squared gradient by its full random length costs at most $3l$ in conditional expectation since the iterate is already fixed. For $l\le N$ apply the last display and $Hl\le2N$. Otherwise use bounded gradients. Returning to $\theta$ multiplies the loss by $LT$.

The waiting argument uses the ability to select groups without biasing their prompts. Unbiasedness of one raw stale update alone would not justify that selection. Nor does it require a queue to have reached equilibrium.

## 4. Why a lower bound is harder than a variance example

We prove the other direction by constructing actual verifiers and known policies. There are two costs. During a sufficiently long initial delay the observations can miss entire portions of the task. Even with no delay, finding a small gradient requires learning a sequence of hidden locations. A learner may jump to any point, probe the steep sides of a region, reuse a trajectory for arbitrarily many parameter values or pool answers across prompts. We charge the information of a probe to **its own squared gradient**, including for steep probes. A bounded objective on all of Euclidean space would invite escape to infinity if its gradient simply decayed there. Our objective is periodic.

In §§5–8 write $U=2+M$ and choose an odd $d$ between $C_d\log U$ and $C_d\log U+2$, with a sufficiently large absolute $C_d$. The integer $m\ge 16$ will be of order $(Nb)^{1/3}$ with a fixed prefactor. We may suppose $m\le C_m U$ and increase absolute precision constants below to accommodate any fixed $C_m$. Numerical constants in upper estimates for the geometry and information below can be chosen independently of $C_m$. A quantity called polynomial in $d$ has a fixed absolute degree. This convention will let us take polynomially small spatial noise while losing only powers of $\log U$.

## 5. A periodic objective with hidden stationary regions

Work in $z=(t,x)$, with periods $8m$ in $t$ and $2\pi$ in each of $d$ transverse coordinates. Let $a=10^{-3}/d$ and $\delta=a/100$. Put $C_0=0$ in this section and take $C_1,\ldots,C_m$ independent uniform in $[-a,a]^d$. These locations are unknown to the learner. Set
$$
s(t)=\max(0,\min(m,t-1,4m-1-t)),\quad 0\le t\le8m.
$$
For $j\le s\le j+1$ interpolate $C_j,C_{j+1}$ with weights $1-h,h$ where $h=3(s-j)^2-2(s-j)^3$. Write $C(t)$ for the resulting center, including the constant ends. It is continuously differentiable, $\|C'\|\le3a\sqrt d$, with Lipschitz derivative of norm constant at most $12a\sqrt d$.

Take a smooth nondecreasing switch $q$ equal to zero on $(-\infty,0]$ and one on $[1,\infty)$, with positive derivative proportional to $\exp(-1/[v(1-v)])$ on $(0,1)$. Define
$$
B(x)=\sum_j\cos x_j,\qquad H(B)=2q(B+1/2)-1,\qquad r=(d+1)/2.
$$
Use two functions, one for each sign $\nu=\pm1$,
$$
g_j^\nu(y)=1-q((1-\nu\cos y_j)/\delta^2-1),\quad
\psi_\nu(y)=q\left(2\left[\sum_j g_j^\nu(y)-r+3/4\right]\right),\quad
\Psi=\psi_+-\psi_-.
$$
If $\psi_\nu>0$, at least $r$ coordinates have circular distance at most $3\delta$ from the angle with cosine $\nu$. Accordingly on the support at $y=x-C(t)$ we have $\nu B(x)>0.9$ by $r\ge(d+1)/2$ and $1-\cos u\le u^2/2$. The same conclusion holds for adjacent points within $\delta$ in every coordinate. The two supports are disjoint. The gradients of $\psi_+$ and $-\psi_-$ are each coordinatewise nonnegatively proportional to $-\sin y_j$.

Choose periodic functions $f,A$ by smoothing the following step derivatives with a fixed nonnegative smooth even unit-mass kernel supported in $[-1/10,1/10]$ and integrating. Set their minima to $m$.
* $f'$ before smoothing is $-1$ on $(0,4m)$ and $+1$ elsewhere.
* $A'$ before smoothing is $2$ on $(-2,m+2)$ and $(3m-2,4m+2)$, $-(4m+16)/(2m-4)$ on $(m+2,3m-2)$, zero elsewhere, periodically.

Both have mean zero. In particular $m\le f,A\le40m$. Use
$$
F(t,x)=f(t)H(B(x))+B(x)/d+A(t)\Psi(x-C(t)).
$$
Thus $|F|\le81m$. The additive term supplies a transverse derivative even in flat regions of $H$.

### The two geometric estimates

Write $\bar F(z)=\mathbb E F(z+W)$ for any translation noise independent of $z$ with $\Pr(\|W\|_\infty>\epsilon)\le \zeta$ on the torus. One can take $\epsilon$ inverse polynomial in $d$ and $\zeta$ arbitrarily small inverse polynomial in $U$. We choose $\epsilon$ small enough and then $\zeta$ small enough below. Uniformly in all centers the following hold.

1. If $\|\nabla\bar F(z)\|<\lambda_0=\delta/(100d)$, then $s(t)=m$ and at least $r$ of the $x_j-C_{mj}$ are within $4\delta$ of the **same** sign's angle.
2. For every $z'$ within $\epsilon$ of $z$ in maximum norm,
$$
\sum_{i=1}^m\|\nabla_{C_i} F(z')\|^2
\le C(1+\|\nabla\bar F(z)\|^2).
$$

Here is a proof, including control near flat ends of the switches. All first and second spatial derivatives are bounded by $m$ times a polynomial in $d$ (second derivatives almost everywhere with Lipschitz first derivatives). In particular exceptional contributions to expected derivatives can be made smaller than any needed inverse polynomial in $d$.

Set $P(z)=A(t)\nabla\Psi(x-C(t))$. For all nearby $z'$ one has
$$
\|P(z')-P(z)\|\le 10^{-3}\|P(z)\|+d^{-10}.
\tag{1}
$$
Indeed for any $\rho\in(0,1/2)$, $|q''|\le C(1+\log(1/\rho))^2(q'+\rho)$, directly by differentiating and splitting at $1/[v(1-v)]=O(1+\log(1/\rho))$. A coordinate of $\nabla\psi_\nu$ is a constant times the product of two $q'$ factors and $\sin y_j/\delta^2$. When the inner derivative is supported, $|\sin y_j|\ge\delta$. Differentiating this product bounds the gradient norm of each component by a polynomial in $d,1+\log(1/\rho)$ times its absolute value plus the same polynomial times $\rho$. This includes the endpoints by smoothness. Multiplying by $A$, using $|A'|\le4$, disjoint supports and the speed bound gives
$\|DP\|\le p(d)(\|P\|+m\rho)$ for $\rho$ a sufficiently small inverse power of $U$, since $\log U=O(d)$. Integrate this scalar growth bound on the joining segment of length at most $\sqrt{d+1}\epsilon$ to get (1). No width of order $1/m$ is required.

If a gate is active anywhere in the neighborhood, $H=\nu$ is constant there. Thus the averaged transverse derivative is $P(z)$ up to an error bounded by $10^{-3}\|P(z)\|+2d^{-10}+1/\sqrt d$. The derivatives with respect to the hidden locations at $z'$ are negatives of $P(z')$ times the interpolation weights, whose squares sum to at most one. This proves estimate 2. It is automatic if neither gate is active.

For estimate 1, first suppose $t$ is within $1/4$ of $0$ or $4m$. All nearby centers are zero. Every coordinate of the transverse derivative has the sign of $-\sin x_j$ with magnitude at least $|\sin x_j|/d$, evaluated at the displaced point. If some $|\sin x_j|\ge\delta/4$, its sign is stable and the small-gradient test fails. Otherwise all coordinates are near lattice angles and the majority gate is identically one nearby. Indeed their distances are below $\delta/2$ before displacement. Then $A'=2$, $|f'|\le1$ and the averaged time derivative has magnitude greater than $1/2$.

Away from those two turns, $f'$ is locally $1$ or $-1$. If $|B(x)|\le 3/4$ then $\sum_j\sin^2 x_j\ge 1/4$, since rounding each cosine to the nearest sign gives an odd integer sum, and $1-|\cos x_j|\le\sin^2 x_j$. No nearby gate is active and a transverse component again rules out small gradient. Otherwise $H$ is flat nearby. With no nearby gate the time derivative suffices. With one, a small transverse derivative implies $\|P(z)\|\le 2$ by (1). The gate value at the center of the neighborhood must then be below $1/4$ or above $3/4$. In the intermediate range the outer $q'$ is bounded below by a positive constant and $\sum_j g_j^\nu$ is at least $1/4$ from the integers. Some $g_j^\nu$ is at least $1/(4d)$ from $\{0,1\}$. Unimodality of $q'$ gives $q'\ge\min(q,1-q)$ on the switching interval. Thus $\|\nabla\psi_\nu\|\ge c/(d\delta)$, contradicting the bound on $P$ for our constants (on the middle half in output $q'\ge1/4$).

Multiply the time derivative by $\nu$ in the gate neighborhood. Up to error below $1/10$ its mean is
$$
f'(t)+A'(t)\psi_\nu(x-C(t)).
$$
Indeed the motion term is bounded nearby by $3\cdot 3a\sqrt d$ using (1), and variation of the two derivatives and gate values is bounded by a polynomial in $d$ times $\epsilon$, plus the negligible tail. On the rising arc $f'=1$, $A'\ge0$. On the falling arc $f'=-1$, either $A'\le0$, $A'=2$, or we are within $1/10$ of one of the two switches at $m+2,3m-2$. The first two possibilities cannot give a small derivative. In the last possibility we must have the high gate, $s=m$ and $C(t)=C_m$. This proves estimate 1.

## 6. Realization by tokens

Here are details of the observation model. They are important for an optimization lower bound. An oracle supplying a function value with artificial noise, a hidden policy parameterization or an exponentially small reward range would not by itself prove the assertion.

Choose $z=\beta\theta$ modulo the periods, with a fixed translation if desired, where $\beta^2\ge LT/\operatorname{poly}(d)$. We will specify $\beta$ below. The public policy first estimates $z$ on its torus through binary tokens. These tokens depend on the learner's parameter and public random offsets, never on the hidden locations. From them a deterministic decoder obtains $\widehat z$. Round to the nearest point of an independently uniformly shifted rectangular grid, with wrapping, to get $z'$. Grid spacings $h_j$ divide their periods and are between $\epsilon/8$ and $\epsilon/4$. The random shift in coordinate $j$ is uniform in $[0,h_j)$. The **ideal** mean of the label at a grid point is
$$
p(z')=1/2+F(z')/(400m).
$$
Labels are Bernoulli with these means. All responses in one occurrence of a prompt use the same offsets, grid shift and random table of labels, including one common label for each visited cell. Distinct cells use independent uniforms for thresholding. The random table is hidden. For the single-prompt construction generate the offsets, grid and table index separately in each response instead. We first compute with continuous offsets and fresh tables and then make everything finite and deterministic.

### Encoding and accuracy

Write $P_j$ for the period of one coordinate. Use $n=\lfloor c_1 T/(d+1)\rfloor$ repetitions in each of two fine channels per coordinate, with a sufficiently small absolute $c_1$. Set $\sigma$ inverse polynomial in $d$, very small compared with $\epsilon/d^3$, and
$\beta=c_2\sqrt{Ln}\,\sigma$. Take a finest frequency $\omega_j=2\pi 2^{k_j}/P_j$ with nonnegative integer $k_j$ and
$$
1/(\sigma\sqrt n)\le\omega_j\le2/(\sigma\sqrt n).
$$
If the fundamental frequency exceeds the upper endpoint, increase the **encoding period** to an integer multiple of $P_j$ by rounding $\sigma\sqrt n\,2\pi/P_j$ up, then choose dyadic frequencies by the same rule on this longer circle. Reduce the answer modulo $P_j$ at the end. In either case the number of coarser doublings needed from the fundamental to the finest is $O(\log U)$.

At each used frequency $\omega$ give both channels an independent-of-$z$ uniform phase $\xi$ in common, fresh across coordinates and scales. Each token is Bernoulli with probability
$$
\tfrac12+\tfrac14\cos(\omega z_j+\xi)
\quad\text{or}\quad
\tfrac12+\tfrac14\sin(\omega z_j+\xi)
$$
respectively, using the unreduced coordinate $\beta\theta_j$ with its translation. All log Hessians in the parameter have norm at most $L$ by the choice of a small $c_2$, since $\omega\beta\le2c_2\sqrt L$. At each coarser dyadic scale use $\lceil C\log U\rceil$ tokens per channel. Estimate each angle by the argument of the two centered sample means (arbitrary fixed convention at zero), minus its phase. Start at the fundamental. At each finer scale take the lift closest to the preceding location estimate on the encoding circle.

After averaging the phases the angle errors are jointly independent of the input because the true angles with their phases are uniform. The lifting rule commutes with translations, with ties resolved by oriented difference. Thus $\widehat z-z$ modulo the original periods has input-independent law. The same is true after grid rounding, which adds independent uniform displacement for a single response. By Hoeffding, the angular error exceeds $u\in(0,1]$ with probability at most $4\exp(-c n' u^2)$ for $n'$ repetitions, by bounding the two errors of the component means. If all errors are below $1/4$, every lift is the correct one, since twice the preceding angle error plus the new error is below $\pi$. Increasing the repetition constants makes the failure probability at most $\zeta$, including for the fine channels where $n\ge C\log U$. Except for this probability,
$$
\|\widehat z-z\|_\infty\le C\sigma\sqrt{\log U}\le \min_j h_j/(10d).
$$
Indeed one uses the fine error bound with $u=C\sqrt{\log U/n}$. Total overhead for the coarse scales is $O(d\log^2 U)$. Unused tokens are fair coins. The law of $z'-z$ thus gives the noise of §5 and the ideal objective has gradient in $\theta$ equal to $\beta\nabla\bar F(z)/(400m)$.

### Finite offsets, deterministic rewards

For clarity we give the approximation details. Use independent uniform dyadic grids for each phase and grid shift, rounding the continuous uniforms down, with normalized mesh $\Delta=(TU)^{-C}$ or smaller to the next dyadic scale. Also choose an independent uniform index in a set of $I$ elements, a power of two polynomial in $TU$ of sufficiently high degree. The arbitrary-prompt construction includes all these quantities in the prompt. The single-prompt construction takes them as fair leading tokens and uses the corresponding known conditional policy for the rest. This costs $O(\log^2 U\log(TU))$ bits, affordable together with the other channels by $T\ge C_0\log^3 U$ (the function $\log(TU)/T$ decreases in this range).

At fixed centers choose independently for each index and each unshifted cell number a uniform number in $[0,1]$. The verifier outputs its comparison to $p(z')$ for that cell's shifted grid point, say 1 for uniform below threshold. Fixing the numbers gives a deterministic verifier, equivalently a finite binary table. The choice of periods, frequencies and all policy probabilities is public. An index collision across fresh tables in the whole experiment has probability at most $M^2/I$. Up to this error the transcript under the random choice of verifier can be coupled to a process with fresh tables. For a dependent single-prompt batch used below, exact copies of a group include copies of its answers.

Two approximation facts hold to any prescribed inverse polynomial accuracy in $U$ by increasing the constants.

* With high probability in the fixed table, the true gradient **uniformly in parameters**, divided by $\beta/(400m)$, differs from $\nabla\bar F(z)$ by at most this accuracy. First replace each threshold test in the marginal expectation by its mean. Uniform empirical CDF error over the $I$ indices for every cell is arbitrarily small inverse polynomial in $TU$ by Hoeffding on a fine mesh in $[0,1]$ and monotonicity between mesh points. There are at most $\exp(O(d\log U+d\log d))$ cells. The index is otherwise unused. Multiply the CDF error by the uniform bound on the response score divided by $\beta/(400m)$, which is polynomial in $TU$ since individual scores are $O(\sqrt L)$. This proves the first replacement even for an adaptively chosen evaluation point.
* The quantized fresh experiment can be coupled to the continuous fresh experiment, feeding the learner rounded offsets in both, with arbitrarily small inverse polynomial probability of any discrepancy in actions or rewards. At common learner decisions couple all tokens with common uniforms. The probability of a token discrepancy per response is $O(T\Delta)$. Given identical sampled angle data, lifting is stable except within $O(\Delta)$ in angular units of a tie. In the continuous experiment, each scale's angle error has density bounded by a polynomial in $T$ uniformly in the parameter. Indeed, sum over the at most $(T+1)^2$ pairs of counts and bound the conditional probability of those counts by one against uniform phase. New phase data are independent of the preceding scales, so doubling the preceding error and testing the new oriented difference obeys this same bound up to constants. With no tie change, the displacement of the estimate is at most a polynomial in $TU$ times $\Delta$ by the explicit finite frequencies. Rounding to a different cell then has probability at most another polynomial times $\Delta$, by independent uniform grid translation. With cell number fixed, smoothness of $p$ gives the same bound for a changed label under common uniforms. Union bound over marginal response errors, without requiring independence within an occurrence. The coupling is sequential conditional on a common past. It works also for the single-prompt decoder by presenting only the quantized fair-bit strings to the learner.

The second comparison for one marginal response also bounds the difference of ideal mean gradients in the first assertion. Use the score identity conditioning on offsets. Scores on matching paths differ by $O(T\sqrt L\Delta)$ from phase quantization, by bounded derivatives of the two Bernoulli log probabilities in angle. On mismatches use the uniform score bound. The decoder and the reward depend on counts and offsets, never directly on $\theta$. All comparisons here can therefore have failure probability $<10^{-3}$ and normalized gradient error $<\lambda_0/10$, with room to spare. In particular there is no need for an approximation uniform over learners' discontinuous decision rules in any distance between their parameter values. The transcript coupling uses equality until the first discrepancy.

## 7. The information bill

Work in the continuous fresh experiment, including independent offsets and the learner's seed in the transcript $Y$ if needed. The decision rule gets the quantized data as above. In the arbitrary-prompt construction there are $B$ fresh tables per step. In the single-prompt construction there are $BG$, or $G$ if we copy one whole group across all prompt occurrences. Denote the corresponding count by $b_*$. Choose independent groups for the first two rows. For the third use either independent heterogeneous prompts or the copied single prompt, whichever gives the smaller $b_*$. Then $b_*=b$ in all four cases.

Let $\mathcal I$ be the expected sum of squared derivatives of log transcript likelihood with respect to all $C_i$, averaged also over their prior. Only the fresh labels contribute. Conditional on the nonlabel draws at a step, each distinct cell of each fresh table contributes
$$
\frac{\sum_i\|\nabla_{C_i}F(z')\|^2}{(400m)^2 p(z')(1-p(z'))}.
$$
A repeated label from that cell contributes zero new information. This is the conditional score identity, not a derivative through the algorithm. For fixed observations its queries are fixed. The score increments have mean zero and hence orthogonal cross terms. The likelihood with respect to parameter-independent coins and a fair bit per revealed cell is positive and smooth in the hidden locations.

For one table, good decodes lie within $\min h_j/(10d)$ of the query before rounding. The expected number of cells meeting that box is at most $\prod_{j=0}^d(1+1/(5d))\le e$, by the independent grid shift, irrespective of the number of responses sharing it. Every such shifted point is within $\epsilon$ of the query. Use geometric estimate 2 there. For other cells use the uniform polynomial-in-$d$ bound for a single contribution and charge it to each bad decode, of which there are at most $M\zeta$ in expectation over the experiment. For zero delay this proves
$$
\mathcal I\le \frac{C b}{m^2}\sum_{n=1}^N(1+\mathbb E\|\nabla\bar F(z_n)\|^2)+1.
\tag{2}
$$
This is why the learner does not recover a factor $G$ by querying one prompt very accurately on a steep wall. There it can get more information, but it pays for the wall in its stationarity criterion.

We give the reverse information inequality explicitly. For the uniform law on an interval of length $2a$ and a positive smooth likelihood $v$,
$$
\operatorname{Ent}(v)=\mathbb E[v\log(v/\mathbb E v)]
\le C a^2\,\mathbb E[v\,|(\log v)'|^2].
$$
Normalize $\mathbb E v=1$, set $w=\sqrt v$ and $h=2a\sqrt{\mathbb E(w')^2}$. Oscillation of $w$ is at most $h$ and its range straddles 1. For $h\le1$ use $\operatorname{Ent}(v)\le\mathbb E(v-1)^2\le9h^2$, for $h>1$ use $\operatorname{Ent}(v)\le2\log(1+h)$. Tensorization follows by conditioning one coordinate at a time, since entropy of an average is bounded by average entropy by convexity of relative entropy. Apply this on the $d$-cube for $C_i$ with other centers fixed, then integrate over observations and sum. This proves
$$
\sum_{i=1}^m I(C_i;Y\mid C_{-i})\le C a^2\mathcal I.
\tag{3}
$$

Include as candidates every parameter query $z_n$ and every rounded response location $z'$, at most $2M$ points. At a candidate call a **hit** the event that at least $r$ transverse coordinates after subtracting the local center are within $4\delta$ of one sign's angle. Let $E_i$ be any hit with interpolation weight at least $1/2$ on $C_i$. Given the other centers and candidates independent of $C_i$, the chance of $E_i$ is at most
$$
4M\,2^d(8\delta/a)^r\le e^{-c d}.
$$
Indeed a fixed coordinate succeeds with probability at most $8\delta/a$ for a given sign, and the coordinates are independent. Apply the binary divergence bound to the joint law versus the law redrawing $C_i$ independently conditional on $C_{-i}$ and keeping the transcript. This gives
$$
I(C_i;Y\mid C_{-i})\ge cd\,\Pr(E_i)-\log 2.
\tag{4}
$$

Why must **each** of these events be likely if a terminal hit is likely? Fix $i<m$. Simulate a transcript suppressing the term $A\Psi$ in all labels at locations with positive weight on any $C_j$, $j>i$. This changes no label before the first hit at a candidate with such a positive weight. It leaves that first candidate unchanged as well, ordering response locations before the labels they induce. The simulated candidates are independent of the future centers given the prefix. At such a first hit, either $C_i$ has weight at least $1/2$, or some future center has weight at least $1/2$ since only consecutive centers interpolate. The second event has probability at most $m e^{-cd}$ by the same small-box bound in the simulation. A hit at $s=m$ guarantees such a first hit. For $i=m$ the terminal hit itself suffices. This argument permits guesses of arbitrary distant locations.

If the expected average normalized squared gradient $\|\nabla\bar F\|^2$ were below $\lambda_0^2/10$, estimate 1 at a uniformly random time would give a terminal hit with probability at least $9/10$. Equations (3)–(4) give $\mathcal I\ge c m d/a^2$. Equation (2) gives at most $C Nb/m^2+1$. Choose $m=\lceil C_*(Nb)^{1/3}\rceil$ with a sufficiently large absolute $C_*$. The two bounds contradict one another. More directly, the argument only needs the expected truncated probability of a near-stationary query to infer a hit, while (2) uses the full loss. To transfer the full loss through the couplings of §6, take their failure probabilities inverse polynomial smaller than $\lambda_0^2$ divided by a uniform squared bound on $\|\nabla\bar F\|$, available from §5. The true expected loss averaged over fixed verifiers and centers is at least $c\beta^2\lambda_0^2/m^2$, hence so is the supremum. This is the promised sampling term. If $K$ fresh inner batches use the same snapshot, the right side of (2) can increase by a factor at most $K$ in the gradient term because the snapshot itself is a charged iterate. For any fixed $K$ the proof still goes through with constants depending on $K$.

## 8. The delay term

Use the same construction with $m=16$. In the first $h=\min(N,1+\lfloor\tau_4^{1/4}\rfloor)$ batches take all snapshots from the initial decision. Thereafter use zero delay. These deterministic ages meet the specified moment bound.

The initial decision is independent of the centers. So are **all response locations** in this prefix, jointly with that decision, before generating labels. In particular a union bound shows that with probability $1-o(1)$ none of those locations is a hit having positive weight on $C_j$ for some $j\ge2$. Indeed at such locations some coefficient on an unknown center $C_i$, $i\ge1$, is at least $1/2$. Suppress the gate term in those regions as in §7. In the simulation every prefix decision is independent of $C_m$ conditional on $C_1$. Thus a terminal hit at any of the learner's prefix decisions also has exponentially small probability in $d$ after the union bound. Take $C_d$ large enough for both exceptional probabilities to total less than $1/10$ for every $U$. The coupling to deterministic tasks and estimate 1 force expected loss at least $c\beta^2\lambda_0^2 h/N$. Together with §7 and the maximum of the two lower bounds this proves Theorem 1.

The lower bound concerns observations, not lower bounds on the computation needed to evaluate the verifier. The hard family can use a very large finite table. Dimensional growth, the long-horizon condition, and factors logarithmic in the rollout budget matter. The theorem does not give the short-horizon minimax law, a log-exact result, or a staleness lower bound for a last iterate that need not pay for early mistakes.

## 9. The cost of geometric weighting

Separate the weight, centering and clipping. Work with a single prompt, behavior law $Q$, target law $P$, $\rho=P/Q$ and target feature $v=\nabla\log P/T$ on common support. A response feature $f$ can be $\rho v$ (uncapped), $\min(\rho,c)v$ ([TIC, equation 7](https://arxiv.org/pdf/2508.02833v8#page=5)), or $\rho^{1/|y|}\nabla\log P/|y|$ ([GSPO, equation 7](https://arxiv.org/pdf/2507.18071v2#page=3), before signed clipping). The last denominator matters for variable lengths. An upper cap in TIC **multiplies** even above the cap. Differentiating a clipped minimum instead can give zero. Call $C=\operatorname{Cov}_Q(r,f)$, $r_0=r-\mathbb E_Qr$, $f_0=f-\mathbb E_Q f$. The corrected empirical update $U_G=\sum_i(r_i-\bar r)f_i/(G-1)$ has mean $C$ and exact trace variance
$$
\frac{\mathbb E_Q[r_0^2\|f_0\|^2]-\|C\|^2}{G}
+\frac{\operatorname{Var}_Q(r)\,\mathbb E_Q\|f_0\|^2+\|C\|^2}{G(G-1)}.
\tag{5}
$$
Indeed expand as the mean of $r_{0i}f_{0i}$ minus the average of $r_{0i} f_{0j}$ over ordered unequal indices. The two parts are uncorrelated. In the double sum of the latter only identical and reversed pairs survive. Using $G$ as denominator multiplies the update by $(G-1)/G$. Thus the untruncated trajectory rule is unbiased **after** this correction. The published capped rule need not be.

For any such reward-independent feature the exact worst-case norm of bias over rewards in $[0,1]$ relative to $\mathbb E_P rv$ is
$$
\tfrac12\sup_{\|u\|=1}\mathbb E_Q|u\cdot(f_0-\rho v)|.
\tag{6}
$$
The signed density has integral zero. Put reward one on its positive projection and zero elsewhere. Thus complete bias removal for all rewards forces $f=\rho v+\text{constant}$ on support. In particular it fixes the entire variance (5). For a given verifier the exact mean squared error adds the squared norm of $\mathbb E_Q r(f_0-\rho v)$ to (5). This criterion can favor either correction. With common length $T$ the two estimators agree on-policy before whitening. With common length $\ell<T$, the likelihood weights still agree but the geometric update is $T/\ell$ times the maximum-length update.

### Sharp separations in a product family

Take iid Bernoulli logits with success probability $q=1/3$ under behavior and $p=2/3$ at target, fixed length $T$ a multiple of three, and fraction of successes $X$. The scalar normalized score is $X-p$. Use reward one on $X\le q$ or $X\ge p$, zero otherwise. The true normalized gradient is positive of order $T^{-1/2}$. The upper side of the target binomial gives this by the central limit theorem and uniform integrability of the standardized variables, and the lower side is exponentially small.

* With the trajectory ratio the variance is $\Theta((3/2)^T/G)$ uniformly for $G\ge2$ at large $T$. Squaring the ratio changes the sampling measure to $(3/2)^T$ times a binomial with success probability $8/9$. There $X-p$ stays separated from zero and $r_0$ tends in probability to $1/2$. Also $\mathbb E_Q f=0$. Use (5).
* The geometric feature is $F_g(X)=2^{2X-1}(X-p)$ with $F_g'(q)=2^{-1/3}(1-\log(4)/3)>0$. Its update points in the **wrong direction** with mean $-\Theta(T^{-1/2})$, variance $\Theta(1/(GT))$. Indeed $\sqrt T f_0$ converges in distribution to $F_g'(q)Z$, $Z$ centered normal with variance $q(1-q)$, jointly with $r_0\to\mathbf1_{Z\le0}-1/2$ in distribution. The scaled feature has bounded fourth moment by bounded derivative and the binomial fourth moment. The product has negative mean and positive limiting variance since $|Z|$ is nonconstant. Apply (5).
* For any fixed upper cap $c\ge1$ the TIC feature has exponentially small second moment under $Q$. On $X\le 5/12$ the ratio is exponentially small, and the complementary probability is exponentially small. Its bias thus has order $T^{-1/2}$.

One can get an even larger geometric bias. Give a fair, parameter-independent first bit as the reward. On the zero branch keep the other tokens parameter-independent. On the one branch change iid Bernoulli logits from $q$ to $p>q$. The true gradient vanishes. At fixed $0<q<p<1$, the geometric feature tends on the one branch to $(q-p)\exp(-\mathrm{KL}(q\|p))$, a strictly negative constant, and is zero otherwise. Its covariance with reward stays bounded away from zero. This order is the worst possible at fixed token coverage and $L$ since the normalized score and geometric ratio are then bounded. It persists with any fixed $G$, standard-deviation whitening and positive clip widths in the sampled GSPO update. On mixed groups the one branch has strictly positive advantage and its limiting ratio is below one, so its gradient is active. All other contributions vanish.

There is also a limit to **every** correction based only on stale data at this shift. Compare reward identically zero versus $\mathbf1_{X\ge p}$ in the product family. Normalized gradients differ by $\Theta(T^{-1/2})$ and the two transcripts can coincide except on probability $G e^{-cT}$ by a union bound. On common observations the sum of squared errors is at least half the squared separation. Thus for $G\le e^{cT}/2$ worst-case mean squared error is $\Omega(1/T)$, matching the zero estimate by §2. This is a fixed off-policy estimation statement. Theorem 1 allows the learner to obtain fresh data.

## 10. Finite groups, clipping and fixed points

Here and below use population-denominator empirical standard deviation (divide by $G$) and add $\varepsilon\ge0$ to it. Take the standardized centered reward to be zero on constant groups if $\varepsilon=0$. Write $h(r)$ for the expected standardized advantage conditional on the first reward equaling $r$, or evaluated with that reward inserted and $G-1$ iid others from the prompt. With their mean $m'$ and population variance $v'$ the integrand equals
$$
\frac{(G-1)(r-m')}{\sqrt{(G-1)[(r-m')^2+Gv']}+G\varepsilon}.
\tag{7}
$$
This is nondecreasing, strictly so when $\varepsilon>0$ or $v'>0$. Even for $\varepsilon=0$, any two distinct rewards in the support have strictly ordered $h$ values. The event that all other rewards equal the smaller one suffices. Also $\mathbb E h=0$ by exchangeability. Formula (7), averaged over a multinomial law, handles every finite $G$ and all ties.

For a stale group and an arbitrary finite policy there is a direct exact fixed-point test. With $a$ the random integrand in (7) at $r_y$ under the behavior law, compute $h^+(y)=\mathbb E\max(a,0)$ and $h^-(y)=\mathbb E\min(a,0)$. For a ratio $w$ with signed clipping, replace $w(h^++h^-)$ by
$$
w\left[h^+\mathbf1_{w<1+\epsilon_{\rm high}}+
          h^-\mathbf1_{w>1-\epsilon_{\rm low}}\right].
\tag{8}
$$
Use the chosen fractional slopes at equality. Multiply by the corresponding log derivative of $w$, average under behavior and then over prompts. For token clipping do this at each active token with its length factor and sum. For a score-form cap use $\min(w,c)(h^++h^-)$ times the prescribed score instead. Vanishing of the resulting vector is necessary and sufficient for zero expected one-step direction. This follows by conditioning on one response. In particular a stale single-decision binary group has strictly positive expected success-logit update in the interior unless **both** the success ratio has reached the upper threshold and the failure ratio the lower one (zero slopes at equality). Then every sampled update vanishes, even at a suboptimal target. For example one can move from success probability $1/2$ to $3/4$ with both clip widths $1/5$ and freeze if that behavior policy is held forever. The multiplier cap does not create this plateau.

When refreshed, all ratios are one and positive clip widths leave the direction unchanged. In independent softmax logits at every prompt and prefix, give a leaf $y$ the utility
$$
u_y=h(r_y)/l_y,
$$
where $l_y=T$ for maximum-length scaling or $|y|$ for response-length scaling. At a row reached with probability $d_u$, with branch probabilities $p_i$, the direction in coordinate $i$ is $d_u p_i(V_i-\bar V)$ where $V_i$ is the conditional mean utility down branch $i$ and $\bar V=\sum_i p_i V_i$. Include the prompt mass in $d_u$. It is a score calculation, so these utilities are held fixed when forming the direction. In particular the stationary policies in the closed product of simplexes are exactly those with one reward value on the positive-probability leaves of each positive-mass prompt. To see this, zero replicator motion from the logit direction requires equal logit velocities on supported actions. Their sum is zero, so all are zero. Propagating equal conditional utilities down the tree forces all supported leaf utilities equal. Since $\mathbb E h=0$ and lengths are positive, this forces $h=0$ there, hence a single reward value. Conversely all groups are constant on such a support.

## 11. Global selection with exact whitening

**Theorem 2.** Consider finitely many prompts with finite response trees, deterministic rewards and independent softmax logits at each prefix, started at finite logits. Use any fixed $G\ge2$, $B\ge1$, $K\ge1$ and $\varepsilon\ge0$. The KL coefficient is zero. Take signed token clipping, signed sequence clipping of the full or geometric ratio, or the score-form TIC cap, with fixed strictly positive clip widths. Scale scores as in §10. Assume either

* a common denominator within each prompt, including fixed lengths or maximum-length scaling, or
* at most two distinct reward values per prompt, with arbitrary response lengths.

Use iid prompts and conditionally iid responses per group at the epoch-start policy. Run $K$ gradient-ascent passes per batch with that snapshot fixed, either reusing the batch or sampling fresh such batches each pass. Each pass averages over the batch and uses the same deterministic step $\eta_n$ at outer iteration $n$, fixed before seeing any of that iteration's prompts or responses, with $\sum\eta_n=\infty$, $\sum\eta_n^2<\infty$, $\eta_n>0$. Clip subgradients at equality can use any intermediate slope. No additional penalties, schedules on the clip or parameter projections are needed.

Then expected reward **of the current policy** converges almost surely to the optimum. Whenever at least one positive-mass prompt has unequal rewards, the last-iterate gap almost surely has order
$$
J^*-J(\theta_n)=\Theta\left(\frac1{1+\sum_{j<n}K\eta_j}\right).
\tag{9}
$$
This is a pathwise order, with no uniform bound on the transient. In particular it is not an expected running-time guarantee. Exact whitening can stop distinguishing two unattained values when the supported returns collapse to a third. The proof uses the limiting ordering relative to the **attained** value, never a uniform separation of all returns.

The step restriction has content. On a single binary prompt with two free logits and exact whitening, take $G=2$, $B=K=1$. If one chooses the step **after** observing the current group, take $1/n$ on constant groups and $1/n^2$ on mixed groups. The former have conditional probability $p_n^2+(1-p_n)^2\ge1/2$. Their centered indicators weighted by $1/n$ sum to a convergent martingale by square summability, so the steps have divergent sum and summable squares almost surely. Yet only a mixed group changes log odds, by exactly $1/n^2$ there. Success stays bounded away from one.

### Reduction to a compact limiting flow

Let $\gamma_n=K\eta_n$. The actual logits obey
$$
\ell_{n+1}=\ell_n+\gamma_n b(p_n)+M_{n+1}-M_n
\tag{10}
$$
where $p_n$ denotes all action probabilities, $b$ is the refreshed logit direction of §10 and $M_n$ converges almost surely. Indeed standardized advantages are bounded (including at zero spread), scores and derivatives are bounded on a finite softmax tree, and log ratios are uniformly Lipschitz. For small steps, by induction on the fixed number of passes, movement is $O(\eta_n)$, every ratio is strictly inside the clip and the difference from evaluating the same samples at the initial policy is $O(\eta_n^2)$ in the whole update. Initial sampled gradients centered about $b$ give a martingale sum with summable conditional variances. A finite initial segment causes no problem. Row sums of logits are conserved since every update is made of softmax scores.

Use time increments $\gamma_n$. The motion in the product of probability simplexes tracks the ordinary differential equation
$$
\dot p_i=p_i\left(b_i-\sum_j p_j b_j\right)
\tag{11}
$$
row by row over every fixed late time window, with error tending to zero almost surely. To see this, Taylor-expand softmax in (10). The first-order centered noise, multiplied by the predictable bounded Jacobian, still has convergent sum. Second-order remainders are summable. The drift in (11) is polynomial in $p$ since (7) is a finite sum over groups of constants times path probabilities. Piecewise linear interpolation and the Lipschitz integral inequality now give the asserted tracking, as mesh and tail oscillation go to zero. In particular any subsequential limit at times tending to infinity lies on a full trajectory of (11) contained in the limit set, also for negative times by shifting back a fixed interval and using compactness and uniqueness. Both time directions preserve the support of each row for finite time. Prompts decouple in (11).

### Selection once the reward concentrates

Here are two useful facts, valid also for the deterministic flow with sums replaced by integrals. Work on one prompt of positive mass. In a row let $Z=\sum_i e^{\ell_i}$, $\Delta H=\gamma_n d_u$, $\Delta S=\Delta H/Z$. If $H\to\infty$, then $S\to\infty$ and $\sum p_i\Delta H=\infty$ for every action. Indeed put $y_i=\ell_i-M_i$ in (10). Then $|\Delta y_i|\le C p_i\Delta H$ so $|\Delta e^{-y_i}|\le C'\Delta S$ by bounded shifts and steps. If $S$ were bounded all logits would be bounded below and hence above by conservation, a contradiction. Also $e^{\ell_i}\ge c/(1+S)$ so the exposure of every action diverges by summing $\Delta S/(1+S)$. Induction from the root gives this at every reachable row.

Suppose the prompt's reward distribution converges to a single value $r_0$. The utility of every leaf has a limit from (7), strictly positive above $r_0$, zero at $r_0$ and strictly negative below. Each row selects the largest limiting descendant utility in mean, as we now verify. Induct from the leaves, so the conditional means in its branches tend to constants $q_i$. Put $v=p\cdot q$, $g_i=p_i(q_i-v)$. Taylor expansion in logits as above gives
$$
\Delta v=(\|g\|^2+o(1))\Delta H+\Delta E
$$
for a convergent $E$ (the predictable gradient uses fixed $q$). If the realized $r_0$ is random, take the probability-one events for each of the finitely many possible choices first. On any closed interval avoiding the finitely many $q_i$, $\|g\|^2$ is bounded away from zero when $v$ lies there, by compactness. A late downcrossing of that interval is impossible since steps vanish and the oscillation of $E$ on the tail goes to zero. Distinct lower and upper limits would imply infinitely many such downcrossings, and a limit outside the finite set contradicts divergence of $H$. If the limit were below some $q_i$, then eventually $\Delta y_i\ge c p_i\Delta H$, so $\Delta e^{-y_i}\le-c'\Delta S$, impossible. This proves the induction. At the root the realized limiting mean utility is zero. Thus no leaf can pay more than $r_0$.

### Concentration without assuming the limiting support

We justify the premise by induction on the number of supported edges of a prompt. For the deterministic flow, restrict to supported paths, ignoring unreachable rows. On every face the same two alternatives in the theorem hold. The claim for this flow is that a trajectory tends in reward distribution to its largest supported reward, and backwards to its smallest. The backward assertion follows from the forward one applied to negated rewards since (7) changes sign. A single reward in support is immediate.

Otherwise take a deepest reachable row with different descendant rewards. Each child then has just one supported descendant reward. With a common denominator the maximal child has strictly greater utility than any strictly lower one by (7). With two reward levels and arbitrary lengths the upper level has positive utilities, the lower negative. In both cases the **sum** of the logits over all maximal children has strictly positive drift at every interior point of this face. Indeed the within-set differences cancel and every cross difference is positive. Here and for a restricted face one uses logits just on supported actions, summed to a fixed constant in the row.

No limit point can have the full starting support. Near such a point this drift would be bounded below by a positive constant, the summed logits bounded, and infinitely many visits would spend infinite time in a slightly larger such neighborhood by bounded speed. This contradicts monotonicity. The same argument applies to (10) on its full initial support since the accumulated perturbation converges. For a stochastic trajectory a visit to a full-support limit point also forces such total time by (11) over fixed short windows.

Consequently every point in the limit set lies on a smaller face. By the induction hypothesis, the whole deterministic trajectory through such a point, which stays in that set, approaches its smallest supported reward in backward time and its largest in forward time. At least one single-reward distribution therefore belongs to the compact limit set. Let $r_0$ be the largest such reward. The original trajectory must tend in reward distribution to $r_0$. Otherwise choose a sufficiently small positive radius around the point mass at $r_0$ in reward-distribution space, separating it from all other point masses, with infinitely many departures after arbitrarily close approaches. From approaches tending to the point mass the first exit times relative to entry tend to infinity. Indeed the preimage of the point mass consists of stationary points and the compact flow is tracked for bounded times. Take a limit at the first exits. Its entire negative trajectory remains in the closed ball, so its smallest supported reward must be $r_0$. Its largest must be strictly larger since the exit is on the sphere. Forward invariance contradicts maximality of $r_0$. This proves concentration. The previous selection argument proves optimality and closes the deterministic induction. For the stochastic case use exactly this exit argument with the now established deterministic result on the boundary. A row that becomes unreachable while keeping some of its entries positive is harmless, since at least one previously supported edge was lost to make it unreachable.

### The order of the last-iterate gap

The rate need not assume a unique optimal leaf or a lower bound on any particular optimal path. Let $c_y$ be minus the limiting leaf utility under concentration at the prompt's maximum. It is zero for optimal leaves and strictly positive otherwise. Define
$$
D(\ell)=\sum_x p(x)\sum_y\pi_\ell(y\mid x)c_y.
$$
This is comparable to the true value gap. As $D\to0$,
$$
b(p)=-\nabla D(\ell)+o(D),\qquad
c D\le\|\nabla D\|\le C D,\qquad
\|\nabla^2D\|\le C D.
\tag{12}
$$
For the first assertion, deviations of all utilities from their limits are $O(D)$ by the finite group formula. On the bad leaves this costs $O(D^2)$ after multiplying by their mass. On good leaves of one prompt the deviations are **identical** for a common denominator, so their common term can be subtracted from all leaves by the zero-mean score identity. For variable lengths in the binary case the deviations on good leaves can differ. We address that case separately below. The derivative upper bounds are immediate from bounded path scores and log Hessians. For the lower bound pick a bad path whose prompt-weighted contribution is at least $D$ divided by the total number of paths. Along it conditional future costs change from a vanishing prompt mean to $c_y>0$. On one edge the absolute change is at least $c_y/(2T)$ eventually. The gradient coordinate is this change times the probability of reaching and taking that edge, including prompt probability, at least the path probability.

Under (12), replace $\ell_n$ by $\tilde\ell_n=\ell_n+M_\infty-M_n$. This changes $D$ by a factor $1+o(1)$ and its gradient by $o(D)$ via the derivative bounds and bounded log scores. Now $\Delta\tilde\ell_n=\gamma_n b(p_n)$. Taylor's formula gives a decrease between positive constants times $\gamma_n D(\tilde\ell_n)^2$ eventually. Taking reciprocals and summing gives (9).

### Different lengths among successful responses

The missing term in (12) can be of first order for length normalization. Here is a separate proof of (9) using relative frequencies of the bad leaves. Work on one nonconstant binary-reward prompt. Use its mass times $\gamma_n$ as step $a_n$. Write $q$ for failure probability. From centering, $h_{\rm good}=q k(q)$ and $h_{\rm bad}=-(1-q)k(q)$, where $k=h_{\rm good}-h_{\rm bad}$ has strictly positive limit at zero by (7). Put
$$
A=\sum_{\rm good}\pi_y/l_y,\quad
B=\sum_{\rm bad}\pi_y/l_y,\quad
R_y=\frac{\pi_y/l_y}{B}\quad(y\text{ bad}),\qquad
L_R=\sum_{\rm bad} R_y l_y=q/B .
$$
Here $B$ denotes weighted failure mass, locally in this argument. The logit direction without prompt mass is $k(q)[q\nabla A-(1-q)\nabla B]$. Use again the corrected logits $\tilde\ell$. Evaluate the following quantities there, and put $\Delta t_n=a_n k(0)B_n$. Then
$$
\Delta\tilde\ell=\Delta t_n(v+o(1)),\qquad
v=L_R\nabla A-\sum_{\rm bad}R_y S_y,\quad S_y=\nabla\log\pi_y.
$$
Indeed the shift tends to zero, so **all** path probabilities change by factors $1+o(1)$, uniformly including small ones, and scores change by $o(1)$. The vector $v$ is continuous and bounded on the compact product of the policy and bad-leaf simplexes. Time $t$ diverges since otherwise logits would converge to finite limits, contradicting $B\to0$.

Define $d_y=S_y\cdot v$ and $w=\sum_{\rm bad} R_y d_y$. Taylor expansion gives the following infinitesimal changes per unit of $t$, with errors tending uniformly to zero along the sequence,
$$
\Delta\log B/\Delta t=w+o(1),\quad
\Delta p_i/\Delta t=p_i(v_i-\bar v)+o(1),\quad
\Delta R_y/\Delta t=R_y(d_y-w)+o(1),\qquad \bar v=\sum_jp_jv_j
$$
with the last mean local to each row. Derivatives of log-sums are bounded here because the underlying path scores and their derivatives are bounded.

On every sufficiently late interval of sufficiently large $t$-length the average of $w$ is at most $-1/(2J_b)$ where $J_b$ is the number of bad leaves. We prove this uniform assertion by contradiction. Along intervals with starts and lengths tending to infinity take a weak limit of empirical measures weighted by $\Delta t$. It is supported where $B=0$ and integrates the directional derivative of every smooth test of $(p,R)$ to zero for the displayed vector field. This follows by Taylor expansion and telescoping, since the mesh tends to zero. One can condition the identity on **each support pattern** of positive measure. Indeed multiply the test by products of $x/(x+\epsilon)$ for positive coordinates and $\epsilon/(x+\epsilon)$ for zero coordinates. Every coordinate has derivative $x$ times a bounded function, so the additional derivative terms are bounded and converge pointwise to zero. Use dominated convergence. On such a pattern test next with $\log(x+\epsilon)$ for each supported coordinate and let $\epsilon\downarrow0$. Denoting conditional averages by brackets gives
$$
[v_i-\bar v]=0\quad(p_i>0),\qquad [d_y-w]=0\quad(R_y>0).
$$

On this pattern an unsupported action has $v_i$ equal to minus the $R$ mass of bad leaves using the edge. This follows directly from the categorical score, since then the good-path gradient component vanishes. In each row $\sum v_i=0$, so $[\bar v]\ge0$ by the first identity. Choose a bad leaf with $[R_y]\ge1/J_b$. Its path contains a zero-probability edge since $B=0$. Now $d_y$ is the sum of $v_i-\bar v$ on its path. The supported actions contribute zero in average and the unsupported ones contribute nonpositively, at least one contributing no more than $-1/J_b$. Thus $[w]=[d_y]\le-1/J_b$. Averaging over patterns contradicts the violating intervals.

It follows by summation that $B_n/B_j\le C e^{-c(t_n-t_j)}$ for all late $j\le n$, using bounded slopes on short intervals. Therefore
$$
B_n\sum_{j<n}a_j\le C+C\sum_{j<n}e^{-c(t_n-t_j)}\Delta t_j\le C'.
$$
In the reverse direction $|\Delta\log B|\le C a_n B_n$ implies $\Delta(1/B)\le C'a_n$. Thus $B$ and $q$ have the stated order. Undo the vanishing shift and sum over finitely many prompts. This completes Theorem 2.

## 12. What sharing and reuse can break

Consider two prompts of masses $w,1-w$ with the **same** Bernoulli success parameter $p=\operatorname{sigmoid}(\theta)$ for token one. On the first prompt token one wins by $d_+$, on the second token zero wins by $d_-$, both gaps positive. The true derivative has the sign of $w d_+-(1-w)d_-$. For equal unit lengths, on-policy whitening at finite $G$ gives the sign of
$$
w f(d_+)-(1-w)f(d_-),\qquad
f(d)=\mathbb E_{K\sim\operatorname{Bin}(G,p)}
\frac{d\,Z_K^2}{d\,Z_K+\varepsilon},\qquad
Z_K=\sqrt{K(G-K)}/G
$$
with zero terms at the endpoints. This follows by summing the two possible scores. For $d_+>d_-$ the ratio $f(d_+)/f(d_-)$ is strictly smaller than $d_+/d_-$ at every interior $p$, even with positive finite $\varepsilon$, by comparing summands. For exact whitening the gaps disappear. Equal prompt mass then makes **every** interior point stationary for the refreshed expected direction despite a strictly positive true derivative. With $w=2/5,d_+=1,d_-=1/2$ the direction is strictly reversed everywhere. The fixed-point test (8) covers general shared policies.

### A reversal caused specifically by a second clipped pass

Use the last masses and gaps, now with response lengths **one** on the first prompt and **two** on the second. Any second token is an independent fair bit with zero score. Pay the winning gap on a win and zero otherwise. Use signed token GRPO with response-length division, a single prompt occurrence per batch, $G=2$, exact whitening, clip widths $1/5$ and step $3/5$ on the shared scalar logit. Refresh after each batch. From every finite initial parameter,

* one pass gives $p\to1$ almost surely,
* two passes over the same batch with the clip give $p\to0$ almost surely,
* two passes with no clip give $p\to1$ almost surely.

This example has no noisy reward on any fixed path. The value difference between the two limits is $1/10$.

Here is the calculation. Only mixed groups move. While waiting, a mixed group has probability $2p(1-p)>0$ each trial on either prompt, so the embedded chain of moves is infinite and the prompt masses at its steps are unchanged. Advantages there are $+1,-1$. The first pass moves the logit by $a=3/10$ on the positive prompt or $-b=-3/20$ on the negative. Write $d$ for this signed displacement. On the second pass before clipping, the added movement is
$$
d\frac{e^d}{(1+p(e^d-1))^2},
$$
by differentiating the two likelihood ratios with fixed advantages. The sign is preserved under signed clipping because both terms have that sign.

For one pass the mean displacement is $(2a-3b)/5>0$. For two uncapped passes it is at least
$$
[2a(1+e^{-a})-3b(1+e^b)]/5>0.
$$
These inequalities follow, for example, from $1.16<e^b<1.17$ and $e^a=(e^b)^2$. For two clipped passes, at either extreme the positive prompt loses the dominant second-pass term. As $p\to0$ the rare win ratio tends to $e^a>6/5$ and as $p\to1$ the rare loss ratio tends to $e^{-a}<4/5$. The common-token contribution vanishes in each limit. On the negative prompt the ratios stay strictly in the clip interval since $e^b<6/5$ and $e^{-b}>4/5$. Thus both limiting mean displacements are at most
$$
[2a-3b(1+e^{-b})]/5<0.
$$

All jumps are bounded. A uniformly positive mean gives escape to positive infinity by the bounded martingale difference strong law. In the clipped case the mean is uniformly negative outside some compact interval. On paths eventually avoiding that interval the same law gives escape to negative infinity (enlarge the interval beyond the jump size). Each visit gives a uniformly positive chance of escape forever to the left. Indeed a fixed run of negative prompts moves at least $b$ left per move, past the left endpoint by at least one. A sufficiently small positive exponential of the logit is a supermartingale while left of that endpoint, by the uniform negative drift and bounded jumps. Stopping it bounds the return probability by $e^{-c}<1$. Repeating at separated visits rules out infinitely many returns. This proves all three limits. Thus clipping can change the global answer even when the refreshed expected direction points the right way and the no-clip two-pass comparator also succeeds.

## 13. Scope

Theorem 1 concerns stationarity for sample-only critic-free optimization, not the value of a stationary policy. Its construction works even against non-ratio algorithms. The powers are matched to within logarithmic factors for the specified horizon range and conditional admission model. The unknown-verifier and information constraints are necessary to interpret a minimax question. Additional restrictions, for example requiring every update to be a single capped score average on every arrival, can change the rate. The result is silent on the best such restricted rule.

The exact bias comparison uses fixed behavior and target laws. The convergence theorem is a last-iterate statement for independently parameterized finite trees and refreshed snapshots under decaying steps. It does not claim a comparable guarantee for arbitrary variable-length, many-valued responses with response-length scaling, persistent staleness, unbounded epoch counts, shared neural features or adaptive optimizers. The shared-logit examples distinguish a stationary direction, an optimum and an attracting limit under sample reuse. No claim of priority is needed for the bounds.
