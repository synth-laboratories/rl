# Can a one-phase knapsack bandit attain logarithmic regret?

FRL-374 · Revision 1 · Conjecture · Posed 23 Jun 2021 · [FrontierRL](https://frontierrltheory.com/questions/frl-374.html)

Exploration › Constrained bandits · Stochastic knapsack bandit · Expected regret

A bandit with finite resources learns arm rewards and resource consumption while spending its budget. The one-phase rule re-solves the remaining allocation after every observation without a separate identification phase.

## Formulation

There are m arms and d resources, including time, with known capacities bT for fixed b in (0,1] and known horizon T. Each arm yields independent draws from a fixed joint reward and cost law on [0,1]^(d+1), observed only when selected. Every arm costs b units of time. A known null arm has zero reward and zero other costs. End at T or when a play exceeds a capacity, excluding that play’s reward. At each round form componentwise reward upper and cost lower confidence bounds from clipped empirical intervals with radius sqrt(2 log T/n_i), where n_i counts previous pulls. Maximize optimistic reward over nonnegative allocations subject to the lower cost matrix and remaining capacities, using the known time costs exactly. Sample an arm in proportion to the maximizing allocation.

$$
R_T(I)=O_I(\log T)
$$

Let R_T(I) be expected regret against the optimal dynamic policy knowing the laws. Does there exist a fixed measurable rule selecting an optimistic LP maximizer at each round that makes the bound hold as T grows on every fixed instance I whose population LP, maximizing µ·x subject to Cx≤b1 and x≥0, has a unique optimum with equally many positive coordinates and binding constraints? This is the fixed-instance component of the authors’ joint conjecture. Use upper bound 1 and lower bound 0 for unobserved unknown entries and exact known entries. Select among maximizers allocating all remaining time, which the null arm permits and which ensures a nonzero allocation before the final round. The initialization, treatment of known entries and tie convention complete the pseudocode editorially.

## What the evidence establishes

- **Li et al. · Jul 2021** · [Proposition 5, p. 8](<https://proceedings.mlr.press/v139/li21s/li21s.pdf#page=8>) — An explicit identification phase followed by re-solving gives logarithmic regret for a fixed nondegenerate instance, with constants depending on LP gaps and conditioning.
- **Sankararaman & Slivkins · Dec 2021** · [Theorem 3.2, p. 5](<https://proceedings.neurips.cc/paper/2021/file/c3395dd46c34fa7fd8d729d8cf88b7a8-Paper.pdf#page=5>) — PrunedUcbBwK attains logarithmic regret against a fixed-distribution benchmark in a best-arm optimal model with one resource besides time.
- **Chen et al. · Dec 2024** · [Theorems 4.1 and 5.2, p. 9](<https://papers.nips.cc/paper_files/paper/2024/file/a0e1c2c40fc245b5fe7251ea33fbb045-Paper-Conference.pdf#page=9>) — A different re-solving rule gives logarithmic regular-instance regret and near-square-root worst-case regret when every non-null action reveals an independent sample of a shared external factor.
- **Elumar et al. · 9 Oct 2026** · [Section 5, comparison algorithms, p. 16](<https://arxiv.org/pdf/2501.18560v2#page=16>) — The authors explicitly identify the original One Phase regret analysis as open, and implement a skipping adaptation for their own prefix-budget setting.

Learning arbitrary per-arm reward and cost laws under bandit feedback is distinct from the model where each play reveals a common external factor.

## Source

Xiaocheng Li, Chunlin Sun, Yinyu Ye · [The Symmetry between Arms and Knapsacks: A Primal-Dual Approach for Bandits with Knapsacks](<https://proceedings.mlr.press/v139/li21s/li21s.pdf#page=9>) · ICML 2021 · Section 6, Algorithm 2, p. 9.

[Explicit fixed-instance and worst-case conjecture · June 2021 preprint, p. 14](<https://arxiv.org/pdf/2102.06385v3#page=14>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-374) · [All questions](../../../README.md)
