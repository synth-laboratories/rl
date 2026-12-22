# Can unrestricted Bellman queries beat the inverse-linear error rate?

FRL-456 · Revision 1 · Open question · Posed 26 May 2023 · [FrontierRL](https://frontierrltheory.com/questions/frl-456.html)

Planning › Bellman oracle complexity · Finite discounted MDP · Bellman residual

Accelerated value iteration nearly attains the best possible Bellman-residual rate when every new iterate is formed from previous residuals. Could queries at completely new value vectors achieve a better rate when discounting is very weak?

## Formulation

Consider finite discounted MDPs with unknown transition and reward tables, rewards in [0,1], and exact oracle Tγ(v)(s)=max_a[r(s,a)+γPsa v], where Psa is a stochastic transition row. The known discount is γₖ=1−1/(k+1) at budget k≥1, and the optimal discounted value V*γ satisfies ||V*γ||∞≤1. A deterministic method knows k and the state and action counts. Its only access to an instance is the full vector Tγ(v) at any requested real state vector v. No maximizing action or action-specific value is returned. After at most k adaptive queries it returns any real vector uₖ. There is no span restriction. State and action counts are arbitrary finite positive integers and may depend on k.

$$
\lim_{k\to\infty} k\sup_{M:\,\|V^*_{\gamma_k}\|_\infty\le1}\|T_{\gamma_k}u_k-u_k\|_\infty=0
$$

Does a single deterministic algorithm exist whose worst-case residual over all the stated dimensions and instances is little-o(1/k)? The black-box access, deterministic restriction, unit distance bound from zero, near-unit discounts, and order improvement are editorial choices isolating the high-discount regime of the authors’ broader question. The returned vector may be unqueried, and its residual is evaluated externally to the query budget.

## What the evidence establishes

- **Lee & Ryu · Dec 2023** · [Theorem 5, p. 7](<https://proceedings.neurips.cc/paper_files/paper/2023/file/a8f2713b5c6bdcd3d264f1aa9b9c6f03-Paper-Conference.pdf#page=7>) — A one-action finite MDP supplies a lower bound γᵏ/(1+γ+⋯+γᵏ) times initial sup norm value error for iterates formed from the span of earlier Bellman residuals. At the selected near-unit discount this has inverse-linear order for unit initial error.
- **Zurek & Chen · Dec 2025** · [Theorem 4.2 and following discussion, p. 8](<https://papers.nips.cc/paper_files/paper/2025/file/bd8284e53b6d177cbede82def77d4951-Paper-Conference.pdf#page=8>) — Halpern followed by ordinary iteration attains the same order for every initialization and discount. The theorem also applies to contractive maps on general normed spaces.
- **Chen et al. · 11 Aug 2025** · [Theorem 1, p. 3](<https://arxiv.org/pdf/2403.19911v2#page=3>) — For maximum-norm contractions on a unit cube of dimension d, arbitrary queries can attain residual ε in O(d log(1/ε)) queries. This estimate depends explicitly on d.
- **Diakonikolas et al. · 18 Dec 2026** · [Theorem 2 (see also Remark 2, p. 2), p. 5](<https://arxiv.org/pdf/2612.31196v1#page=5>) — Theorem 2 gives a lower bound for randomized evaluation queries to general maximum-norm nonexpansive cube maps. Its extension to contractions in Remark 2 requires a contraction gap smaller than the residual tolerance. The hard maps need not have Bellman structure.

Access to the transition tables, action-specific Bellman values, or fixing an upper bound on the number of states changes the oracle problem.

## Source

Jongmin Lee, Ernest K. Ryu · [Accelerating Value Iteration with Anchoring](<https://proceedings.neurips.cc/paper_files/paper/2023/file/a8f2713b5c6bdcd3d264f1aa9b9c6f03-Paper-Conference.pdf#page=8>) · NeurIPS 2023 · Section 4, discussion following Theorem 5, p. 8.

[Original formulation · May 2023 preprint, p. 8](<https://arxiv.org/pdf/2305.16569v1#page=8>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-456) · [All questions](../../../README.md)
