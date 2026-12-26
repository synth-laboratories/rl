# FRL-835 · Private experts at every horizon and gap profile

Cesari and Colomboni already obtained the optimal worst-case minimum-gap order for pure differential privacy. This manuscript refines the question by fixing every sorted gap, including possible ties or deterministic endpoint means. [Cesari and Colomboni, Theorem 1](https://arxiv.org/pdf/2605.29148v1#page=5)

## A finite-horizon benchmark

Let $0=\Delta_1\le\cdots\le\Delta_K=D$ be the gaps. Assume the full loss vectors are iid and their coordinates are independent within a round. For $0\le p\le1-D$ and $n\ge0$, let $C_i$ be independent binomial counts with $n$ trials and mean parameter $p+\Delta_i$. Define
$$
r_n(\lambda,p)=\mathbb E\frac{\sum_i\Delta_i e^{-\lambda C_i}}{\sum_i e^{-\lambda C_i}},
\qquad
B_T=\max_{0\le p\le1-D}\sum_{n=0}^{T-1}r_n(\varepsilon,p).
$$
The worst-case minimax pseudo-regret for this profile lies between $B_T$ and a universal constant times $B_T$ for every horizon and every $\varepsilon>0$. The maximization uses one location $p$ for the whole horizon. The lower bound comes from swapping Bernoulli counts and comparing the resulting probability ratios with the ordered posterior gaps.

A single anytime strategy attains the upper bound. It converts each observed loss into a coin flip with that mean, draws a leader from a complete preceding dyadic block with weights $e^{-\varepsilon C_i/2}$, and repeats the leader for the next block. Only actions are released. The transcript satisfies pure privacy for replacement of a whole loss vector. With the same conversion, Gumbel, Laplace and positive exponential perturbations at scale $2/\varepsilon$ all attain the benchmark up to constants. [Wu and Wang, Algorithm 1](https://arxiv.org/pdf/2502.10997v2#page=3)

## Eventual cost and full-block Laplace

For a unique best action, put $m=\min(1/4,1-D)$ and
$$
H=\max_{2\le i\le K}\frac{\log i}{1+\log(1/(1-\Delta_i))}
$$
with zero contribution at $\Delta_i=1$. The worst-case eventual pseudo-regret is of order
$$
1+\frac{\log K}{\varepsilon}+H+
m\sum_{i=2}^K\frac{1}{i\Delta_i}.
$$
This holds also for iid loss vectors with dependent coordinates. The finite-horizon comparison to $B_T$ uses independent coordinates. When $D\le3/4$, the eventual statistical term simplifies, up to constants, to the rank-weighted gap sum. For $h$ groups of $h$ actions at doubling gaps starting at $d$, that sum is of order $\log(1+h)/d$.

Full-block Laplace selection on raw losses at scale $2/\varepsilon$ also attains the worst-case minimum-gap order and a sharper rank-sum upper bound. On the proposed doubling-gap sampling scale, the manuscript gives examples where expected mistakes are far from uniformly balanced. A finite-horizon example also separates the three raw-loss selection rules from their profile-optimal converted versions.

The [verification scope](review/scope.md) identifies 110 Lean propositions, including the count-order comparison, binomial CDF slope and winner transport, and the partition inequality with explicit constant eight. The [manuscript](manuscript.md) supplies the distributional and minimax arguments. Human technical review is pending. Priority remains unestablished.

[Full argument](manuscript.md) · [Literature review](review/literature.md) · [Exercise](exercise.md)
