# What a label-corruption budget can hide

**Yes.** For offline Bradley–Terry comparisons the inverse of the least-covered direction can multiply the entire corruption budget. We also determine the exact large-sample policy loss in a two-coordinate model. The answer depends on whether the adversary acts before or after randomized response.

## Problem and theorem

[Zhou, Wu and Orabona, Appendix C](https://arxiv.org/pdf/2505.15694v1#page=13) conjecture the necessity of the inverse coverage factor in their corruption term. They also conjecture that the order of corruption and local privacy matters by the stated randomized-response factor. They outline a contraction and coupling argument. Earlier work already separates the two orders under other contamination and coverage conventions. See the [comparison with prior results](review/literature.md). We give a pair of instances for the unregularized policy loss and a matching decision rule for the following two-coordinate specialization.

Use finite contextual bandits with known context distribution and behavior policy. Each of $n$ independent records contains a context, two independent actions drawn from that policy in this context, and a bit $Y$. Put $X=\phi(s,a_1)-\phi(s,a_0)$. Given these inputs the bit has success probability $\sigma(\theta^\top X)$ with $\sigma(z)=(1+\exp(-z))^{-1}$. The feature dimension is $p\ge2$. Assume $\theta^\top{\bf1}=0$, $\|\theta\|_2\le 1$, $\|\phi\|_2\le1$, within-context feature diameter at most $0<D\le2$ and $\mathbb E XX^\top\succeq\xi I$, with $0<\xi\le D^2/(2p)$. The primary question takes $p=2$, $D=1$. Setting $D=2$ uses only the unit feature norm. Reward is $\theta^\top\phi$. A policy may use any available action at deployment. Its loss is optimal expected reward minus its expected reward, including its action randomization in both the expectation and the policy definition.

The learner knows the context distribution, the available actions and features in each context, the behavior policy, $\alpha$ and $\xi$. A batch adversary may change up to $\lfloor\alpha n\rfloor$ bits, $0\le\alpha\le1/2$, after inspecting the batch at its stage. The learner may know all design quantities and the budget. Let $R_n$ be the infimum over learning rules of the smallest $b$ such that the probability of loss strictly greater than $b$ is at most $1/3$ uniformly over instances and adversaries. Randomization in selecting a policy is included in the failure probability. For a private protocol the infimum also permits selecting the channel from the class stated below.

For ordinary labels set $r=c=1$. For local label privacy use a known independent binary-output channel applied to each bit. Its two output probabilities for each symbol satisfy the likelihood inequalities of pure $\epsilon$-local privacy, $\epsilon>0$. Channels may depend on the public input tuple and may differ by record. They do not depend on other labels or past outputs. The channel kernels are public, assigned independently of the labels and use fresh independent coins. In each experiment the learner observes the public context and ordered action tuples, any kernel assignments and only the final reported bits. Intermediate bits, edit indicators and channel coins stay hidden. The adversary at each stage knows the kernels and sees the bits at that stage. A pre-channel adversary does not see the future response coins. Privacy here refers to the channel guarantee for its own input bit. An arbitrary operation on a batch before the channel can change how information about the original data flows. Define
$$
r=\frac{e^\epsilon-1}{e^\epsilon+1},\qquad
c=\begin{cases}
1 &\text{if corruption precedes privacy},\\
r &\text{if corruption follows privacy}.
\end{cases}
$$
Randomized response, which retains the bit with probability $(1+r)/2$, gives the stated finite-sample upper bound and attains the limit with this known design. Our lower bound holds for every allowed channel.

Let $h(t)=\sigma(t)-1/2$, $\zeta_0=\xi/D^2$ and
$$
T(a)=\begin{cases}
0 &a\le0,\\
\log((1+2a)/(1-2a))&0<a<h(D),\\
D&a\ge h(D).
\end{cases}
$$
Thus $h(T(a))=\min(h(D),\max(0,a))$. For $p=2$ we obtain
$$
\frac12\max\left\{T\!\left(\frac{\alpha-3\sqrt{\alpha/n}}{c\zeta_0}\right),
 \min\left(D,\frac1{2r\sqrt{n\zeta_0}}\right)\right\}
\le R_n\le
\frac12 T\!\left(\frac{\alpha}{c\zeta_0}+\frac1{r\sqrt{n\zeta_0}}\right).
$$
Every lower bound holds for all $p$ in the stated range. In particular **the limit in two coordinates** for fixed parameters is
$$
\lim_{n\to\infty}R_n=\tfrac12 T\!\left(\frac{\alpha}{c\zeta_0}\right).
$$
This is $2\alpha/\xi+O((\alpha/\xi)^3)$ for ordinary labels and $D=1$ as the ratio tends to zero. For $0<\alpha/\xi\le1/8$ we have $\alpha/\xi<h(1)$. In this range the limit is at least $2\alpha/\xi$ by $h(t)\le t/4$. This gives the requested universal constant. The post-privacy factor is $1/r$ in the small-corruption slope. The formula includes saturation, so for large budgets the ratio of risks need not be $1/r$.

## Where to hide the comparisons

Fix an orthonormal basis $u_1,\ldots,u_p$ of feature space with $u_1^\top{\bf1}=0$. Every context offers all actions $\pm Du_j/2$. Context $j$ has probability $w_j\ge 2\zeta_0$ with equality at $j=1$. Allocate all excess probability to context 2. In context $j$ the logger uses the two actions on axis $j$ uniformly. Hence
$$
\mathbb E XX^\top=\tfrac{D^2}{2}\sum_j w_j u_j u_j^\top.
$$
The smallest eigenvalue is exactly $\xi$. Use the two parameters $\theta=\pm(t/D)u_1$ with $0<t\le D$. Only comparisons with $X=\pm D u_1$ distinguish them. Their combined probability is $\zeta_0$. Yet in every context the corresponding extreme action on axis one achieves value $t/2$. The losses of any given policy under the two parameters sum to $t$, so no policy is strictly better than loss $t/2$ for both.

Compare both laws to the one at $\theta=0$. An informative raw bit needs a change with probability $h(t)$ to couple it to a fair bit. With privacy first, let $p_1,p_0$ be a channel's probabilities of output one on the two inputs. Then $|p_1-p_0|\le r$. For $p_1\ge p_0$ add the inequalities $p_1\le e^\epsilon p_0$ and $1-p_0\le e^\epsilon(1-p_1)$, and exchange inputs otherwise. Thus the corresponding probability of a change after privacy is at most $r h(t)$. A coupling is implementable from the observed bit by flipping a symbol whose probability exceeds its null probability. If the symbol has probability $p$ and null probability $p_*<p$, flip it with probability $(p-p_*)/p$ using fresh coins. In an asymmetric channel the symbol with this excess can have probability below one half. For corruption first, privatize the coupled bit afterward with the specified channel. The two comparisons are each with the same null law.

Apply the construction independently across records conditional on public data. If more changes than allowed are proposed, leave the batch untouched. By independent uniforms the count of changes is stochastically bounded by $\mathrm{Bin}(n,\zeta_0 c h(t))$, even if channels differ. For $t=T((\alpha-3\sqrt{\alpha/n})/(c\zeta_0))>0$, the mean is at most $n\alpha-3\sqrt{n\alpha}$, and the variance of that binomial is at most $n\alpha$. Chebyshev bounds the probability of exceeding $\lfloor n\alpha\rfloor$ by $1/9$. Thus each law after allowed corruption is within $1/9$ in total variation of the null law. At least one of the two laws has failure probability at least $1/2-1/9>1/3$ for every threshold below $t/2$. The argument allows randomized learners. A randomized adversary giving this lower bound can also be reduced to a fixed random seed by averaging. The construction can be specified separately under either parameter, which suffices for the worst case. At $t=0$ the bound is immediate.

For the ordinary-label lower bound one can also take $D=1$, $t=\alpha/\xi\le1$. Then the expected number of changes is at most $n\alpha/4$. If $n\alpha\ge36$, the overflow probability is at most $4/(9n\alpha)$ by Chebyshev. This simpler choice gives the finite lower bound $\alpha/(2\xi)$ used in the formal check. In the two-point design the learner can simulate all public data from the indicator of an informative pair and a sign-oriented bit. On informative pairs draw the order fairly and complement the bit when the order is reversed. On other pairs draw the public tuple from its conditional law and supply an independent fair bit. These kernels agree across hypotheses. Thus any policy procedure yields a randomized test from these records by choosing the sign with smaller policy loss, breaking ties arbitrarily. A sign error incurs loss at least $t/2$.

For the sampling term use no corruptions. Any binary channel above is a postprocessing of randomized response. Given the latter's output one or zero, output one with respective probabilities
$$
\frac{p_1+p_0}{2}\pm\frac{p_1-p_0}{2r}.
$$
These are in $[0,1]$ by the privacy inequalities on both output symbols, and give the required probabilities. On an informative comparison the two randomized-response probabilities are $1/2\pm r h(t)$. Their KL divergence in either direction is
$$
 2r h(t)\log\frac{1+2r h(t)}{1-2r h(t)}
 \le r^2t^2/2 .
$$
Indeed, $h$ is increasing and concave on the positive half-line with $h(0)=0$, $h'(0)=1/4$. Thus $r h(t)\le h(rt)$ and $h(t)\le t/4$. For $t=\min(D,1/(2r\sqrt{n\zeta_0}))$, the joint KL is at most $1/8$ by conditioning on the public design and adding over records. Total variation is at most $1/4$ by Pinsker. Averaging the two error probabilities gives at least $3/8$ for each threshold below $t/2$.

## A decision rule that attains the limit

In two coordinates the parameter subspace is a line. Write $\theta=s(t/D)u_1$ for $s=\pm1$, $0\le t\le D$. Let $x=u_1^\top X/D$ and $\zeta=\mathbb E x^2\ge\zeta_0$, known from the design. Put $\mu=\mathbb E[x(Y-1/2)]$. By symmetry and concavity,
$$
s\mu=\mathbb E |x| h(t|x|)\ge \zeta h(t).
$$
For the final reported bits $Z_i$ after the specified protocol with randomized response, use
$$
L=\frac{1}{nr\zeta}\sum_i x_i(Z_i-1/2),\qquad
a=\frac{\alpha}{c\zeta_0}+\frac1{r\sqrt{n\zeta_0}}.
$$
Then $sL\ge h(t)-a$ with probability at least $3/4$.

To see this, first consider privacy followed by corruption. The statistic before the final corruptions has mean $\mu/\zeta$ and variance at most $1/(4nr^2\zeta)$ by independence and the second moment of a centered bit. The final changes cost at most $\alpha/(r\zeta)$. With corruption followed by privacy, call the corrupted raw bits $Y_i'$. Subtract from $L$ the term $\sum_i x_i(Y_i'-Y_i)/(n\zeta)$, bounded in absolute value by $\alpha/\zeta$. The resulting score has conditional mean $\sum_i x_i(Y_i-1/2)/(n\zeta)$ given all raw data and corruptions. Its conditional variance is $(1-r^2)\sum_i x_i^2/(4n^2r^2\zeta^2)$. Total variance is therefore at most $1/(4nr^2\zeta)$. This argument permits coordinated data-dependent corruptions. The ordinary case is recovered with $r=1$. Chebyshev proves the claim.

Consider the two policies maximizing and minimizing $u_1^\top\phi$ separately in each context. Mixing them equally gives loss at most $D/2$, enough when $a\ge h(D)$. Otherwise put $t_0=T(a)>0$. Return a stochastic policy that, in each context, selects the maximizing action with probability
$$
p(L)=\operatorname{clip}_{[0,1]}\Bigl(\frac12+\frac{L}{2t_0 h'(t_0)}\Bigr)
$$
and the minimizing action with the complementary probability. The reported policy value averages over these two actions. By symmetry the probability assigned to the better extreme is $p(sL)$. The difference in expected reward between extremes is at most $t$. Hence on the claimed event the loss is bounded above by
$$
\max\Big\{0,\ t\Big(\frac12-\frac{h(t)-h(t_0)}{2t_0 h'(t_0)}\Big)\Big\}.
$$
The function $g(t)=t h(t)$ is convex on $[0,2]$ because
$$
g''(t)=h'(t)(2-2t h(t))\ge0.
$$
Its tangent inequality at $t_0$ bounds the last display by $t_0/2$. This proves the upper bound, using randomized response for every positive $\epsilon$. Another eligible channel could ignore the label entirely.

The exact limit uses a known comparison design, stochastic output policies, a one-dimensional identifiable reward parameter and independent noninteractive bit channels. It does not assert an exact constant in unrestricted dimension, for a different loss such as KL-regularized reward, or for private communication mechanisms outside the stated class.
