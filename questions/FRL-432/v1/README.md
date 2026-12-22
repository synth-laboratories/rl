# Can many tied best arms give logarithm-free minimax regret?

FRL-432 · Revision 1 · Open question · Posed 29 Sept 2026 · [FrontierRL](https://frontierrltheory.com/questions/frl-432.html)

Exploration › Stochastic bandits · Multiple optima · Minimax regret

Multiple exactly optimal arms can make exploration easier, particularly when most arms are optimal. The known minimax rate still has logarithmic gaps in its dependence on the number of optimal arms and the horizon.

## Formulation

Let K≥2, T≥K and 1≤A≤K−1 be known integers. In a stationary K-armed bandit with unknown mean rewards μ_i∈[0,1], exactly A arms share the largest mean μ*. Each pull yields the reward of that arm with independent centered 1-sub-Gaussian noise. A randomized policy π may adapt its next arm to its observed rewards. Write Ξ_{K,A} for the class of environments with exactly A optimal arms, including all such reward laws, and R_T^π(ν)=E_ν^π[Σ_{t=1}^T (μ*−μ_{I_t})] for expected cumulative regret. No positive lower bound on the gaps of the suboptimal arms is known to the learner, and the identities of the A optimal arms are unknown.

$$
\inf_\pi\sup_{\nu\in\Xi_{K,A}} R_T^\pi(\nu)=\Theta\!\left(\frac{K-A}{\sqrt{KA}}\sqrt T\right)
$$

Can the near-matching upper and lower bounds be made free of logarithmic factors, with absolute constants uniformly across all K,A,T in this range? Independent stationary arm streams specify the usual stochastic interpretation of the source's sub-Gaussian noise. The policy may know A, and the question concerns expected regret.

## What the evidence establishes

- **Zhu & Nowak · Dec 2020** · [Section 2, MOSS and upper bound, p. 3](<https://proceedings.neurips.cc/paper_files/paper/2020/file/670c26185a3783678135b4697f7dbd1a-Paper.pdf#page=3>) — Known hardness based on the ratio of total arms to best arms permits subsampling followed by MOSS, recovering a near-minimax guarantee in that hardness parameter.
- **Ji et al. · 1 Oct 2026** · [Theorem 4.1, p. 5](<https://arxiv.org/pdf/2609.38659v2#page=5>) — A refined analysis of random subsampling gains the additional factor (K−A)/K in expected regret, up to logarithmic factors.
- **Ji et al. · 1 Oct 2026** · [Theorems 5.1 and 5.2, p. 6](<https://arxiv.org/pdf/2609.38659v2#page=6>) — Separate lower bounds for sparse and dense sets of optimal arms jointly match the upper bound up to logarithmic factors. The sparse-regime proof already gives a constant-factor lower bound.

Unknown A, high-probability regret and identifying an optimal arm under a terminal sampling budget are separate statistical objectives.

## Source

Kaixuan Ji, Qiwei Di, Qingyue Zhao, Heyang Zhao, Quanquan Gu · [Bandits with Multiple Optimal Arms: Minimax Regret and Non-Adaptivity](<https://arxiv.org/pdf/2609.38659v2#page=12>) · arXiv 2609.38659v2 · Section 7, Conclusion, p. 12.

[Original formulation · September 2026 preprint, p. 12](<https://arxiv.org/pdf/2609.38659v1#page=12>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-432) · [All questions](../../../README.md)
