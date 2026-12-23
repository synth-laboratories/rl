# A Bayesian regret gap with independent Dirichlet rows

No. A two-state example gives
$$
\sup_{\beta\in D}\inf_\pi L(\pi,\beta)=\frac14
<\frac12=\inf_\pi\sup_{\beta\in D}L(\pi,\beta).
$$
The example concerns the [Bayesian regret question](../../../questions/FRL-484/v1) with a comparator that knows the realized kernel.

## Exact reduction

Let $S=\{0,1\}$, $s_0=0$, $A=\{x,y\}$, $H=2$ and $\rho(s,a)=s$. The kernel is time homogeneous. Write $X=P(1\mid0,x)$ and $Y=P(1\mid0,y)$. The two coordinates are independent beta variables of arbitrary strictly positive shapes. Conversely any two such laws are permitted by taking the corresponding two-coordinate Dirichlet rows and completing both unused rows independently, for example with shapes $(1,1)$.

Every randomized history-dependent policy has a first-action probability $p=\Pr(x)\in[0,1]$ independent of the kernel draw, and every $p$ is realized. The first reward is zero. At the second decision the reward has already been determined by the current state. Thus even a policy that infers something from that state cannot exploit it for more reward. Its expected return at a fixed kernel is $pX+(1-p)Y$ and the informed comparator obtains $\max(X,Y)$. All four transition rows remain genuine random rows. The reduction removes only choices and randomness that cannot change either payoff.

## Prior first

Let $a=\mathbb E X$ and $b=\mathbb E Y$. A best response uses the larger mean. Pointwise on the unit square,
$\max(X,Y)\le X+Y-XY$. Independence gives
$$
\inf_p L(p,\beta) \le a+b-ab-\max(a,b)
=\min(a,b)(1-\max(a,b))\le \frac14.
$$

For the lower bound take independent $\mathrm{Beta}(t,t)$ variables with $t>0$. They have mean $1/2$ and second moment $(t+1)/(2(2t+1))$, by taking ratios of beta integrals. Since $\max(X,Y)\ge X^2+(1-X)Y$ (a convex combination of $X$ and $Y$), the optimal expected regret is at least
$$
\frac{t+1}{2(2t+1)}+\frac14-\frac12=\frac{1}{4(2t+1)}.
$$
Let $t$ decrease to zero through positive values.

## Policy first

At $p=1/2$ the pointwise loss is $|X-Y|/2\le1/2$. Against any fixed $p$, use $\mathrm{Beta}(1-t,t)$ for the action chosen with smaller probability and $\mathrm{Beta}(t,1-t)$ for the other, where $0<t<1/2$. The informed comparator can always use the higher-mean action. Expected loss is therefore at least $\max(p,1-p)(1-2t)$. Taking the supremum gives at least $1/2$ for every $p$. This proves the claim without allowing concentrations of zero or assuming an extremal prior is attained.

For strict separation alone, two fixed pairs of shapes suffice. Put $(5,1)$ on the less used action and $(1,5)$ on the other. The mean gap is $2/3$, so the loss is at least $1/3$, strictly above $1/4$.

## Why the restriction matters

If nature can mix the two reversed priors equally, both arms have marginal mean $1/2$ and the informed value is at least $1-t$. This restores the lower bound $1/2-t$ on the prior-first side. The mixture is generally dependent across rows. The learner's own randomization was fully allowed throughout.

## The same example with more actions

The same construction with $K\ge2$ actions yields $(K-1)K^{-K/(K-1)}$ and $1-1/K$. With $a$ the largest mean, the first value is at most the maximum of $1-(1-a)^K-a$, since $\max_i X_i\le1-\prod_i(1-X_i)$. Differentiation gives the stated maximum at $a=1-K^{-1/(K-1)}$.

For sharpness use iid $\mathrm{Beta}(at,(1-a)t)$ at this $a$. Round each $X_i$ to the nearer endpoint $B_i$ with a fixed tie rule. Then
$$
\mathbb E|X_i-B_i|\le2\mathbb E[X_i(1-X_i)]
=\frac{2a(1-a)t}{t+1}\to0.
$$
Thus $\mathbb E B_i\to a$ and the error in the expected maximum is at most the sum of the rounding errors. The independent rounded variables give the required limit. For policy first, the uniform policy loses at most $1-1/K$ pointwise. Making one least-played action nearly certain to succeed and the others nearly certain to fail gives the matching supremum.

## Which two-decision problems have a value?

**Theorem.** For any finite specification in the specified model with $H=2$, the game values are equal if and only if a single first action is optimal for every kernel. In this case both values are zero. Otherwise the gap is strict.

Let $g(s)=\max_a \rho(s,a)$, $m_0=\min_s g(s)$, $M_0=\max_s g(s)$, and put
$$
 L_i=\rho(s_0,i)+m_0,\qquad U_i=\rho(s_0,i)+M_0 .
$$
There is a common optimum exactly when some $i$ has $L_i\ge U_j$ for all $j\ne i$. In particular if $M_0=m_0$ there is a common optimum. With a positive spread the condition says the initial reward lead must cover the entire range of possible best second rewards.

**Reduction.** A greedy second decision is always optimal. The total conditional value of first action $i$ is
$$
 X_i=\rho(s_0,i)+P(\cdot\mid s_0,i)\cdot g .
$$
Thus every coordinate in $[L_i,U_i]$ can be realized, all choices jointly, and under a product prior they are independent. The following argument works even if the interval widths differ, as long as each is positive.

Let $x(\omega)$ be a corner, choosing $U_i$ when $\omega_i=1$ and $L_i$ otherwise. Write $w_q$ for the product law of independent bits with success probabilities $q_i$. With $\Delta$ the probability simplex, the values in the question are respectively
$$
 B=\max_{q\in[0,1]^K}
 \left\{\mathbb E_{w_q}\max_i x_i-\max_i\mathbb E_{w_q}x_i\right\},\quad
 R=\min_{p\in\Delta}\max_\omega\{\max_i x_i(\omega)-p\cdot x(\omega)\}.
$$

For $B$, conditional on the vector $X$ round each coordinate to its endpoints by a fresh independent coin preserving its conditional mean. The rounded coordinates are still independent. Jensen's inequality for the maximum increases the first term weakly and leaves the means unchanged. For $R$, every point in the box is a convex combination of corners and the loss is convex. Conversely any deterministic corner is approached by concentrating the mean of each Dirichlet row at the desired endpoint state. To realize arbitrary independent Bernoulli corners in the limit, take row parameters $t\mu_i$ with strictly positive mean vector $\mu_i$ approaching a mixture of the two endpoint states with weights $1-q_i,q_i$ as $t\downarrow0$. Conditional on a row $P_i$, draw $J_i\sim P_i$ independently in each row. Then
$$
 \mathbb E\|P_i-e_{J_i}\|_1
 =2\mathbb E(1-\textstyle\sum_s P_i(s)^2)
 =\frac{2t}{1+t}(1-\textstyle\sum_s\mu_i(s)^2)\to0.
$$
The last equality follows from the Dirichlet second moments. The $J_i$ are independent with laws $\mu_i$, and the maximum is Lipschitz in the coordinate vector. Hence both expressions have the asserted limiting interpretation within the original family. The maxima and minima in these two finite formulas exist by continuity and compactness.

**Strictness.** Fix optimizers $p,q$ and suppose $B=R>0$. Every supported action of $p$ must maximize mean reward under $q$, and every corner with positive probability under $q$ must attain the maximum regret against $p$. Indeed,
$$
 B\le \mathbb E_{w_q}[\max_i x_i-p\cdot x]\le R
$$
and equality forces both conditions.

At a maximizing corner let $j$ be any action of maximum value. Since the regret is positive $p_j<1$. Raising its value would increase the regret if possible. Lowering any other supported action would likewise increase the regret if possible. Thus $x_j=U_j$ and $x_i=L_i$ for every supported $i\ne j$.

Independence puts positive mass on two special corners $x^+$ and $x^-$, the coordinatewise largest and smallest realizable values under $q$. Choose a winner $j$ at $x^+$. Some supported $i\ne j$ exists, since otherwise the regret there is zero. This $i$ is at $L_i$ even at $x^+$. It is therefore constant and its mean $L_i$ is maximal. At $x^-$ every coordinate is at most its own mean, hence at most $L_i$. So $i$ is a winner there, forcing $x_i^-=U_i>L_i$, a contradiction.

We have proved equality is impossible at positive $R$. If there is no common best action, any policy gives some $i$ positive mass and an adversary can put that coordinate at $L_i$ and another strictly above it. Thus the minimum, which is attained, is strictly positive. Conversely a common optimum gives zero in both games.

### Computing the values

If a common best action exists, both values are zero. Otherwise $M_0>m_0$ and $\max_i U_i>\max_i L_i$. In this case one scalar suffices for the prior-first side. For $v\in[\max_i L_i,\max_i U_i]$ set
$$
 q_i(v)=\min\{1,(v-L_i)/(U_i-L_i)\}.
$$
The corresponding largest mean equals $v$. Among choices with largest mean $v$ each probability has been made as large as possible, maximizing the expected maximum by monotonicity. Sort $U_1\ge\cdots\ge U_J>\ell=\max_i L_i$ and put $U_{J+1}=\ell$, ignoring lower upper endpoints. Then
$$
 B=\max_v\left\{\ell+\sum_{i=1}^J(U_i-U_{i+1})
   \left[1-\prod_{a\le i}(1-q_a(v))\right]-v\right\}.
$$
The formula uses the chance of at least one success in a prefix. The policy-first side is the linear program
$$
 R=\min_{p\in\Delta}\max_j\left\{U_j-\sum_i p_i L_i-p_j(U_j-L_j)\right\}.
$$
For fixed comparator $j$ the maximizing scenario raises $j$ and lowers every other action. This is a special case of the usual interval regret reduction. The formulas compute both values without enumerating transition kernels.

## The separate utility game

The [original open-questions paragraph](https://proceedings.mlr.press/v206/buening23a/buening23a.pdf#page=5) also asks about expected utility. For **all** positive finite horizons under the same fixed-reward, unrestricted-transition assumptions, the learner's maximin and nature's minimax utility coincide at
$$
 g(s_0)+(H-1)m_0.
$$
A greedy learner obtains at least this on every state path. Conversely, let $s_-$ minimize $g$, and take a product prior with each row mean giving mass at least $1-\epsilon$ to $s_-$. Positive parameters suffice. Conditional on the sampled kernel, at every step the chance to transition elsewhere is at most $\sum_{s,a}[1-P(s_-\mid s,a)]$, uniformly in the possibly adaptive history. Averaging bounds the per-step chance by $|S||A|\epsilon$. On visiting $s_-$ a reward is at most $m_0$, elsewhere at most one. The expected return is therefore at most the displayed value plus $(H-1)|S||A|\epsilon$ for every policy. Let $\epsilon\downarrow0$. Numerical equality uses infima over priors. An attaining positive-parameter prior need not exist. This claim concerns known deterministic rewards with every transition row free.
