# Can planning for every goal share work when action discounts vary?

FRL-213 · Revision 1 · Open question · Posed 28 Oct 2021 · [FrontierRL](https://frontierrltheory.com/questions/frl-213.html)

Planning › Discounted graph planning · Known deterministic model · Exact arithmetic time

In a known deterministic environment, each action can discount future costs by a different amount. Can an exact planner share computation across goals when the discount varies by action?

## Formulation

The input is a known directed multigraph with n vertices and m edges, with at least one outgoing edge per vertex. Every edge e incurs a real cost c(e) and discounts all subsequent costs by γ(e) in (0,1). For each ordered pair of vertices s and t, return the infimum of the discounted cost over all finite walks from s to t, or +∞ if t is unreachable. Ending the walk at t is optional on any visit to t, and a length-zero walk is allowed when s=t. Walks can repeat vertices. Their costs can approach the infimum without attaining it. The output is a table of exact distances for all ordered pairs.

$$
D(s,t)=\inf_{e_1\cdots e_k:s\to t}\ \sum_{i=1}^{k}c(e_i)\prod_{j<i}\gamma(e_j),\qquad T(n,m)=o(mn^2)
$$

Can all exact distances be computed in o(mn²) strongly polynomial time? Count exact arithmetic and comparisons with a bound that depends only on graph size, even when discounts are arbitrarily close to one.

## What the evidence establishes

- **Karczmarz · 28 Oct 2021** · [Section 1, Discounted APSP, and footnote 5 on p. 4, p. 3](<https://arxiv.org/pdf/2110.15070v1#page=3>) — Computing all start values for one fixed target costs O(mn). Repeating that computation gives the baseline O(mn²) for all targets.
- **Karczmarz · 28 Oct 2021** · [Theorem 1.3, p. 4](<https://arxiv.org/pdf/2110.15070v1#page=4>) — A deterministic algorithm takes O(n³ᐟ²m³ᐟ⁴) time up to logarithmic factors when all edges share a discount, including when that discount is part of the input.
- **Madani et al. · Jan 2009** · [Section 5.2, final bound, p. 10](<https://omadani.net/pubs/2009/ddmdpsSoda09.pdf#page=10>) — The original all-pairs algorithm takes randomized O(n²√m) time up to logarithmic factors in the uniform-discount problem.
- **Jiang et al. · 20 Oct 2025** · [Theorem 1.4, p. 5](<https://arxiv.org/pdf/2510.17740v1#page=5>) — Obtains approximate generalized min-cost flow with guarantees that depend on numerical scale and tolerance. It permits additive conservation and cost errors.

The question uses one deterministic successor per action and requires exact distances for every goal.

## Source

Adam Karczmarz · [Improved Strongly Polynomial Algorithms for Deterministic MDPs, 2VPI Feasibility, and Discounted All-Pairs Shortest Paths](<https://arxiv.org/pdf/2110.15070v1#page=4>) · arXiv 2110.15070v1 · Section 1.1, paragraph after Theorem 1.3, p. 4.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-213) · [All questions](../../../README.md)
