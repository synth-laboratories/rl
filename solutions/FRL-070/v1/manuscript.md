# The exponential price of greedy pair selection

Yes. Greedy preference learning with a fixed second sampler can require an exponential multiplier. No subexponential $f$ satisfies the [question's inequality](../../../questions/FRL-070/v1). Even restricting to $\delta=1/4$ and two candidate models forces
$$
f(\eta)\ge\frac{e^{\eta-6}}{64(\eta+1)\eta^3}\qquad(\eta\ge64).
$$
One and the same instance works for **all** ways of breaking likelihood ties, including a randomized fit or a fit that favors the truth every time the likelihoods agree. The reference and the two models depend on $\eta$. The separate all-confidence normalization issue is discussed below.

## Three actions, strictly interior comparisons

Fix one context, $\eta\ge64$, and actions $A,B,O$. Write
$$
q=(\eta+1)e^{6-\eta},\quad a=\tfrac12-q,\quad p=\eta e^{-\eta a},\quad
o=1-p-q,\quad \rho=(p,q,o),\quad T=\left\lfloor\frac{1}{16q}\right\rfloor.
$$
The decoy $P_0$ has $P_0(i,j)=1/2+a(\mathbf1_{i=A}-\mathbf1_{j=A})$. The table shows row win probabilities. Reverse pairs are complementary, diagonal entries are $1/2$.

| Pair | Decoy $P_0$ | Truth $P_*$ |
|---|---|---|
| $A,B$ | $1-q$ | $q$ |
| $A,O$ | $1-q$ | $1-2q$ |
| $B,O$ | $1/2$ | $1/2$ |

The class is $\{P_0,P_*\}$. The common $A,O$ comparison can strictly favor the decoy. The rare $A,B$ comparison would typically reveal its error.

For later constants, $e^{\eta-6}\ge(\eta/4-1/2)^4\ge(3\eta)^2\ge4\eta(\eta+1)$. Thus $\eta q\le1/4$ and $0<q\le1/256$. Also $e^{\eta a}\ge e^{\eta/2-1}\ge(\eta/6+2/3)^3\ge16\eta$, so $0<p\le1/16$ and $o\ge9/10$. In particular $T\ge4$, $Tq\le1/16$ and $T\ge1/(32q)$.

## An equilibrium fact for each possible fit

In either model, the two-player game has value $1/2$ by interchange symmetry and convex-concave minimax on the two finite simplices. Strict relative-entropy regularization gives a unique best response to any opposing mixture, including at a saddle point. Interchanging the players interchanges their saddle strategies, so the equilibrium uses a common mixture. For row scores $u_i$ against a mixture, the maximizing distribution is proportional to $\rho_i e^{\eta u_i}$ by the relative-entropy identity. The same rule holds for the other role after reversing the comparison.

The decoy payoff is $1/2+U(x)-U(y)$ where $U(x)=a x_A-D(x\|\rho)/\eta$ and $D$ is relative entropy. Its equilibrium is
$$
\pi=(\eta,q,o)/Z,\qquad Z=1+\eta-p\in[\eta,\eta+1],
$$
since $\eta U(x)=\log Z-D(x\|\pi)$. Thus $\pi_A\ge1/2$.

The true equilibrium $(x,y,z)$ in order $A,B,O$ also satisfies **$x\ge1/2$**. Subtract the score of $O$ from the other two scores in the best response to itself. With $s=2a-q$,
$$
xo=zp\exp(\eta(a-q-sy)),\qquad yo=zq\exp(\eta sx).
$$
Suppose $x<1/2$. The second equation gives $yo\le q e^{\eta/2}=(\eta+1)e^{6-\eta/2}$. For $\eta\ge64$,
$$
e^{\eta/2-6}\ge(\eta/8-1/2)^4\ge(4\eta/5)^2 .
$$
Together with $o\ge9/10$ this gives $\eta y\le2$. The first equation now gives $xo=z\eta e^{-\eta(q+sy)}\ge z\eta e^{-3}\ge2z$, using $e^{-3}\ge(3/4)^{12}\ge1/32$. This contradicts $x<1/2$, $y\le2/\eta$ and $x+y+z=1$.

## A strictly wrong likelihood fit for the entire continuation

Take the event $E$ with these requirements.

1. In round one draw $O,O$ and allow either label. The likelihoods are tied.
2. In round two draw $A,O$ in that order, and let $A$ win. Whichever model was fitted after round one, the conditional probability of this step is at least $(1/2)o(1-2q)$. Now the decoy has strictly higher likelihood.
3. In all later rounds avoid $B$, and require $A$ to win every comparison of $A$ with $O$ in either order. Self-comparisons can receive either label.

After step two every prefix satisfying the requirements has strictly higher likelihood under the decoy, since the likelihood ratio can only stay fixed or be multiplied by $(1-q)/(1-2q)>1$. Hence each later round draws from $\pi,\rho$ independently. Conditional on a successful prefix the next-step probability is
$$
s_0=\pi_A(p+o(1-2q))+\pi_O(o+p(1-2q))\ge 1-4q.
$$
Equivalently, the probability of drawing a $B$ is at most $q+q/Z$ and the upset probability is at most $2q$. Multiplying the conditional lower bounds gives
$$
\Pr_*(E)\ge o^3(1-2q)(1-4q)^{T-2}/2
\ge (9/10)^3(15/16)(3/4)/2>1/4.
$$
The only likelihood tie preceding these strict decisions can be broken arbitrarily, even after conditioning on the first label.

## Exploitation and information

At each round from three through $T$ on $E$, test the first player's policy against pure $B$. The minimizing player can do at least this well. The resulting gap multiplied by $\eta$ is
$$
G=\eta a\pi_A+D(\pi\|\rho)-\log(1/q)
=2\eta a\pi_A-\log Z-\log(1/q).
$$
Here $P_*(B,\pi)=1/2+a\pi_A$. The regularization cost of playing $B$ is subtracted. Since
$$
2\eta a\pi_A\ge(\eta-2)\eta/(\eta+1)\ge\eta-3,\qquad
\log Z+\log(1/q)\le\eta-6,
$$
we have $G\ge3$. Cumulative regret on $E$ is at least $3(T-2)/\eta$, discarding the nonnegative gaps in the first two rounds.

On **any** history, put $u_t=(P_0(i_t,j_t)-P_*(i_t,j_t))^2\in[0,1]$ and $b_t=1+\sum_{s<t}u_s$. With two models the squared width is $u_t/b_t$, regardless of orientation. This counts the small discrepancy on $A,O$ as well. Since $0\le u_t/b_t\le1$, it is at most $2(\log b_{t+1}-\log b_t)$. Taking the supremum over histories gives $d_{\rm GP}\le2\log(T+1)$.

Any success event of probability $3/4$ intersects $E$. On the intersection, $\log(8T)\le\eta$ and $2\log(T+1)+\log4\le3\eta$, so the proposed bound implies
$$
3(T-2)/\eta\le3 f(\eta)\eta^2 .
$$
Combine $T-2\ge T/2$ and $T\ge e^{\eta-6}/(32(\eta+1))$ to obtain the claimed lower bound.

## Why the exponent is sharp at fixed confidence

The following written comparison gives the order of the existing dimension-dependent upper bound of [Wang, Hong and Wang, Theorem 2](https://arxiv.org/pdf/2609.13564v2#page=11), allowing a separate first-round cost for the present initialization.

Condition on the history and a context in any round after the first. Let $\pi$ be the fitted equilibrium, $\rho$ the reference, $u_i=\widehat P(i,\pi)$ and $v_i=P_*(i,\pi)$. Define $F(z)=\eta^{-1}\log\sum_i\rho_i e^{\eta z_i}$. The fitted equilibrium satisfies $\nabla F(u)=\pi$. The true gap against a minimizing best response is exactly $F(v)-F(u)-\langle\pi,v-u\rangle$, by symmetry and the relative-entropy variational identity. On the segment between $u$ and $v$ every score lies in $[0,1]$, so every tilted probability is at most $e^\eta \rho_i$. The Hessian is $\eta$ times a categorical covariance. Taylor's formula and Jensen give the gap bound
$$
\frac{\eta e^\eta}{2}\,\mathbb E_{i\sim\rho,j\sim\pi}
    (\widehat P(i,j)-P_*(i,j))^2 .
$$
Reversal symmetry makes this the squared error under the **sampled** orientation. Averaging over the new context gives a conditional expectation given the past.

Here are details of the adaptive conversion. Write $z_t$ for the observed context and ordered action pair, and $U_t$ for its width given the earlier observations. For each fixed candidate $P$ let $L_s(P)$ be its label likelihood ratio to truth through round $s$ evaluated on the realized designs. On true-probability paths the product
$$
\sqrt{L_s(P)} \exp\left(\frac12\sum_{t\le s}(P(z_t)-P_*(z_t))^2\right)
$$
is a nonnegative supermartingale started at one. Indeed the conditional mean of the square-root ratio at a given design is the Bernoulli affinity, at most $\exp(-|P-P_*|^2/2)$. This follows by Cauchy–Schwarz on square roots, which bounds squared total variation by the sum of squared root differences. The design may depend on the past. By Markov and a union bound over $N$ candidates and $T$ prefixes, except with probability $\delta/2$ every likelihood maximizer used after round one has sum of past squared errors at most $2\log(2NT/\delta)$. At its current design its squared error is bounded by $(1+2\log(2NT/\delta))U_t^2$.

For clarity, the past-error bound is measurable before the current draw. Whenever it holds, the same width inequality holds at **every** possible current design, so it also bounds the conditional expected squared error by the corresponding conditional width expectation. Let $X_t=U_t^2\in[0,1]$ and $b_t$ be its conditional mean before context and action draws. Since $e^{-x}\le1-(1-e^{-1})x$ for $0\le x\le1$, the exponential of $\sum_t((1-e^{-1})b_t-X_t)$ has mean at most one. With another failure probability $\delta/2$,
$$
\sum_t b_t\le\frac{d_{\rm GP}+\log(2/\delta)}{1-e^{-1}} .
$$
This proves an upper bound of
$$
\frac12 + C\eta e^\eta(d_{\rm GP}+\log(2/\delta))\log(2NT/\delta).
$$
At the reference the first gap is at most $1/2$. For $\delta\le1/2$ this term is absorbed by taking $f(\eta)=C'(1+\eta e^\eta)$. This establishes exponent one in that range. No exact polynomial prefactor is claimed.

## The literal high-failure-probability endpoint

The question asks for all $\delta\in(0,1)$. If the class has one member, $d_{\rm GP}=0$. Take two actions, uniform reference, one context and a known separable model with nonzero advantage in $(0,1/2)$. Its regularized optimum differs from the reference at any finite $\eta>0$, giving a deterministic positive first-round gap. At $T=2$, the displayed right side in the question tends to zero as $\delta\uparrow1$ for any fixed finite multiplier. Thus literally no finite multiplier covers that endpoint. An additive first-round term, $\log(2/\delta)$, or restricting $\delta\le1/2$ removes this issue. The exponential lower bound above survives all three repairs up to constants.
