# How the result relates to earlier regret bounds

## The question and the comparison rate

Ji, Di, Zhao, Zhao and Gu explicitly ask about the remaining logarithmic factors in [Section 7 of the September 2026 preprint](https://arxiv.org/pdf/2609.38659v1#page=12). The [October revision](https://arxiv.org/pdf/2609.38659v2#page=12) retains that question. Their [model](https://arxiv.org/pdf/2609.38659v2#page=4), [upper bound](https://arxiv.org/pdf/2609.38659v2#page=5) and [lower bounds](https://arxiv.org/pdf/2609.38659v2#page=6) identify the scale $(K-A)\sqrt{T/(KA)}$ up to logarithmic factors. Their introduction already gives the sharp upper rate when $A=K-1$ by choosing two distinct labels and using a two-arm minimax algorithm. The chance of including the one bad arm is then $2/K$.

The [earlier paper by Zhu and Nowak](https://proceedings.neurips.cc/paper_files/paper/2020/file/670c26185a3783678135b4697f7dbd1a-Paper.pdf#page=3) uses subsampling and MOSS to exploit the fraction of optimal arms. [De Heide et al.](https://arxiv.org/pdf/2103.12452v2#page=3) study many optimal arms with particular attention to separation from worse arms. Our question takes a supremum allowing arbitrarily small gaps. The relevant class fixes the **exact** number of optimal arms. This distinction matters, for example, in comparing a lower bound that allows one uniquely optimal arm to one for $K-1$ maximizers.

## A sparse upper bound follows from earlier work

Audibert and Bubeck introduced [MOSS](https://www.jmlr.org/papers/volume11/audibert10a/audibert10a.pdf#page=21) for minimax stochastic bandits. [Lattimore’s unbalanced MOSS algorithm](https://arxiv.org/pdf/1511.00048#page=5) uses arm-specific confidence widths and negative penalties. Theorem 2 bounds regret by $252 B_j$ if arm $j$ is optimal and the vector $B$ meets its feasibility condition. Its Lemma 4 controls the downside of an index over possible sample sizes. Our penalty has the same basic purpose. The [new calculation](../manuscript.md) uses geometric update counts, a different bonus and two conditional estimates, including one that keeps the total allowance of the suboptimal positions visible.

For clarity, one can already derive a logarithm-free $O(\sqrt{T/p})$ guarantee from that theorem, where $p=A/K$. Randomly permute the arms, put $u=1-p/2$ and assign position $j=0,\ldots,K-1$ the budget
$$
B_j=4\sqrt{T/p}\,u^{-j/2}.
$$
Apply Theorem 2 to the prefix with $B_j\le T$, using its sole arm if the prefix has size one and any arm if empty. The sufficient feasibility inequality for a nontrivial prefix follows from
$$
\sum_j T/B_j\le\frac{\sqrt{Tp}}{4(1-\sqrt u)}
\le\sqrt{T/p}\le B_0,
$$
since $1-\sqrt u\ge p/4$. The reward means fit the theorem's unit range condition. If the first best arm is at position $J$ inside the prefix, the regret is bounded by $252B_J$. If outside, it is at most $T<B_J$. Sampling without replacement gives $\Pr(J\ge j)\le(1-p)^j$, so comparison with the geometric law gives
$$
\mathbb E[u^{-J}]\le\frac{p}{1-(1-p)/u}=2u\le2.
$$
Consequently $\mathbb E B_J\le8\sqrt{T/p}$. This deduction suffices when $p\le1/2$ but loses a factor proportional to $1/(1-p)$ near one. The deduction is included to credit the reach of the older theorem. The 2015 paper states the general regret frontier.

## Lower bounds and remaining scope

[Ji et al., Appendix B.1](https://arxiv.org/pdf/2609.38659v2#page=15) already give an absolute-constant lower bound of the required order for $A\le K/4$. Our dense construction uses the same idea as their [Appendix B.2](https://arxiv.org/pdf/2609.38659v2#page=17), lowering a set of $K-A$ arms from an all-equal reference. We use Bernoulli observations and compare expected pull counts directly with a squared Hellinger estimate. The count in the error term scales with the size of the bad set. This lets the lower bound keep the small factor $1-p$.

The main additional conclusion is a uniform sharp upper and lower order across the entire range of $A$, including the intermediate dense cases. The approach uses a data-dependent choice among randomly labelled positions and never needs to pull each position. No statement here resolves the [unknown-count problem or Pareto questions](https://arxiv.org/pdf/2609.38659v2#page=12).

The review covered the public preprint versions, related subsampling and quantile regret literature, arm-dependent minimax bounds, and searches for later proofs and formalizations through 22 December 2026. We could not verify all revisions or replies in the [conference discussion](https://openreview.net/forum?id=ImZpSvoiEO). We found no accessible earlier proof for the full stated range. Priority remains subject to review.
