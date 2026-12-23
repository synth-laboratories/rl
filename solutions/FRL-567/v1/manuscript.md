# One logarithm for censored budget allocation

**Yes.** For known completion curves $x^{a_i}$ with $0<a_i<1$ and positive means, expected regret at most $C\log T$ is possible for all $T\ge2$. The rule needs neither the horizon nor a lower bound on the means. A two-task family with fixed minimum mean has a matching lower bound even if every reward is revealed.

Bachoc, Cesa-Bianchi, Cesari and Colomboni ask in [Remark 2](https://arxiv.org/pdf/2508.05844v3#page=7) if the squared logarithm in [Theorem 1](https://arxiv.org/pdf/2508.05844v3#page=6) is optimal. We address the rate for the class by using a different rule specialized to Assumption 1. The behavior of their particular algorithm and simultaneous guarantees for arbitrary monotone curves are separate issues.

We use two ideas in the source paper. [Lemma 3](https://arxiv.org/pdf/2508.05844v3#page=20) controls how far optimal shares lie from zero, and [Lemma 5](https://arxiv.org/pdf/2508.05844v3#page=22) bounds the loss from substituting estimated means by a constant times their squared error in an interior region. Below we give the power-curve calculations explicitly. The step that saves a logarithm is a bound on the **expected error of the next block**, even when the estimate used to choose that block was inaccurate.

## A rule with a one-block memory

Fix $K\ge2$. The $G_t$ are independent reward vectors in $[0,1]^K$ with fixed coordinate marginals and means $\mu_i>0$. Given the past and the allocation, the completion indicators are independent Bernoulli draws with the specified probabilities and independent of the fresh reward vector. The expected payoff at $x$ is $\Phi_\mu(x)=\sum_i\mu_i x_i^{a_i}$. Regret compares the expected total payoff to $T\max_x\Phi_\mu(x)$.

Use consecutive blocks of lengths $1,2,4,8,\ldots$. In each block keep the allocation fixed. In the first block allocate uniformly. For a block of length $n$ let $x$ be its allocation and $p_i=x_i^{a_i}$. At its end estimate the mean of task $i$ by

$$
\widehat\mu_{n,i}=\min\left\{1,\frac{1}{n p_i}
\sum_{t\text{ in block}} B_{t,i}G_{t,i}\right\},
$$

where $B_{t,i}$ indicates completion and $G_{t,i}$ is the reward. A missing reward contributes zero. Only the labeled products and known completion probabilities are needed. Discard older estimates.

For a subsequent block of length $n$ use the preceding estimate $\nu=\widehat\mu_{n/2}$. If all its coordinates are positive, compute the unique maximizer $z(\nu)$ of $\Phi_\nu(x)=\sum_i\nu_i x_i^{a_i}$ on the simplex. Play it if every coordinate is at least $f_n=1/(K\sqrt n)$. In all other cases play uniformly. The rule has $p_i\ge x_i\ge f_n$ in every block.

## A fixed interior region

Write $m=\min_i\mu_i$, $a_-=\min_i a_i$, $a_+=\max_i a_i$ and define

$$
b=\left(\frac{ma_-}{2K}\right)^{1/(1-a_+)},\qquad
\kappa=m a_-(1-a_+).
$$

These numbers are used only in the proof. For any $\nu\in[m/2,1]^K$ the objective is strictly concave, and the divergent right derivative at zero gives an interior maximizer. Indeed, a small transfer from a positive coordinate to a zero one costs at most a constant times the transfer and gains a positive multiple of a strictly smaller power. The common marginal return $\lambda$ satisfies

$$
\lambda=\sum_i a_i\nu_i z_i(\nu)^{a_i}\le K,\qquad
z_i(\nu)=\left(\frac{a_i\nu_i}{\lambda}\right)^{1/(1-a_i)}\ge b .
$$

The equality follows by multiplying each marginal by its budget share and summing. For arbitrary strictly positive estimated means the same first-order equations define a continuous optimizer by strict monotonicity of the sum of the shares in $\lambda$. Thus the rule is measurable. Call an estimate good when $\|\nu-\mu\|_2\le m/2$. If the estimate is good and $f_n\le b$, the proposed maximizer is played. The true optimum $x^*=z(\mu)$ also lies in the region $x_i\ge b$.

## How the estimation error improves

Let $\mathcal H_n$ denote the history at the start of a length-$n$ block, including its chosen allocation. Before truncation each summand divided by $p_i$ has conditional mean $\mu_i$ and conditional second moment at most $1/p_i$. The fresh observations are independent across times given this history. No independence among the coordinates of a reward vector is needed. Truncation cannot increase squared error since $\mu_i\le1$. Consequently

$$
\mathbb E[\|\widehat\mu_n-\mu\|_2^2\mid\mathcal H_n]
\le\sum_i\frac{1}{np_i}\le\frac{K^2}{\sqrt n}.
$$

Suppose $n\ge2$ and $f_n\le b$. By Markov's inequality applied to the preceding block, the probability of a bad input estimate is at most $4\sqrt2 K^2/(m^2\sqrt n)$. When the input is good we have $p_i\ge b$ throughout this block. When it is bad the conditional bound $K^2/\sqrt n$ still holds. Thus

$$
\mathbb E\|\widehat\mu_n-\mu\|_2^2
\le \frac{K}{nb}+\frac{4\sqrt2 K^4}{m^2n}=\frac{A}{n}.
$$

The second term uses the product of a small probability and a conditional mean squared error bound. A simultaneous confidence event covering all times is unnecessary.

## From squared error to regret

On the interior the Hessian of the true objective is diagonal, with each diagonal entry at most $-\kappa$ since $x_i^{a_i-2}\ge1$. For a good input and $f_n\le b$ write $z=z(\nu)$, $d=\|x^*-z\|_2$ and $r=\Phi_\mu(x^*)-\Phi_\mu(z)$. Strong concavity at $x^*$ and optimality of $z$ for the estimated objective imply

$$
\frac{\kappa}{2}d^2\le r\le
\sum_i(\mu_i-\nu_i)\big[(x_i^*)^{a_i}-z_i^{a_i}\big]
\le b^{-1}\|\nu-\mu\|_2 d .
$$

The last step uses the derivative bound $1/b$ on the common region and Cauchy–Schwarz. Hence $r\le 2\|\nu-\mu\|_2^2/(\kappa b^2)$, including $d=0$. The formal proof uses a sharper intermediate inequality. Expand at $z$ instead. The gradient of $\Phi_\nu$ there is constant over coordinates, so its inner product with $x^*-z$ vanishes. The remaining linear term is at most $b^{-1}\|\nu-\mu\|_2d$. The quadratic term is at most $-\kappa d^2/2$. Completing the square gives $r\le\|\nu-\mu\|_2^2/(2\kappa b^2)$.

For a bad estimate every allocation loses at most $K$, which is bounded by $4K\|\nu-\mu\|_2^2/m^2$. Take $L=\max\{2/(\kappa b^2),4K/m^2\}$.

Let $n_0$ be the smallest power of two at least $2$ such that $f_{n_0}\le b$. Blocks through $n_0$ cost at most $2Kn_0$. Each subsequent block of length $n$ has expected cost at most $nLA/(n/2)=2LA$, including any last partial block. At most $1+\log_2 T$ blocks start by time $T$. In particular, with natural logarithms,
$$
R_T\le 2Kn_0+2LA(1+\log T/\log 2)
\le \frac{2Kn_0+4LA}{\log 2}\log T,\qquad T\ge2.
$$
All three quantities $n_0,L,A$ depend only on the exponents, $K$ and $m$. The startup constant can be large when $m$ is small or some exponent is close to one.

## A matching lower bound for the class

[Remark 2](https://arxiv.org/pdf/2508.05844v3#page=7) already mentions logarithmic lower bounds in special cases. Reducing a strongly convex optimization problem to Bernoulli estimation is a classical method, as in [Hazan and Kale, Section 5](https://jmlr.org/papers/volume15/hazan14a/hazan14a.pdf#page=17). Here is an explicit family for this allocation problem, even with full reward feedback. Use two tasks with both exponents $1/2$. Sample $\theta$ uniformly on $[0,1]$ once. Conditional on $\theta$, draw independent $Y_t$ from the Bernoulli law of mean $\theta$ and give task rewards $((1+Y_t)/2,1/2)$. For every fixed parameter the minimum mean is $1/2$ and the model assumptions hold. The random prior only averages these admissible instances.

The optimal first share is $g(\theta)=(1+\theta)^2/(1+(1+\theta)^2)$. Its derivative is at least $2/25$ on this interval. The preceding strong concavity estimate, extended to the boundary by continuity, gives loss at least $(x-g(\theta))^2/16$ for first share $x$.

Grant the learner every previous $Y_t$, and condition on all its independent randomness including the uniforms used for completions. These seeds and past labels determine the past history and current decision. After $s$ observations with $u$ ones, the posterior is beta with parameters $u+1,s-u+1$. The conditional expected squared error of any first share is at least the posterior variance of $g(\theta)$. By taking two independent posterior draws and using the derivative lower bound this is at least $(2/25)^2$ times the posterior variance of $\theta$.

The count $u$ is uniform on $0,\ldots,s$ by integrating the binomial mass against the uniform prior. The average posterior variance is

$$
\frac{1}{s+1}\sum_{u=0}^s\frac{(u+1)(s-u+1)}{(s+2)^2(s+3)}
=\frac{1}{6(s+2)}.
$$

Averaging regret over the prior gives at least $\sum_{s=0}^{T-1}1/[15000(s+2)]$. For every learner and every horizon $T$, some fixed value of $\theta$ has expected regret at least this average lower bound, which is at least $\log((T+2)/2)/15000$ by integral comparison. A learner with full feedback can simulate any censored learner by discarding the additional observations, so the same lower bound applies with censoring. This proves a logarithmic worst-case rate already within a family with fixed positive minimum mean. This conclusion permits the hard parameter to vary with the horizon.
