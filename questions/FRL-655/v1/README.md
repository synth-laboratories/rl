# What is the exact adversarial selectability constant of online contention resolution schemes for the matching polytope?

FRL-655 · Revision 1 · Open question · Adapted from the formulation of 15 Sept 2022 · [FrontierRL](https://frontierrltheory.com/questions/frl-655.html)

Planning › Contention resolution · Adversarial matching polytope OCRS · Optimal selectability constant

Online contention resolution schemes (OCRSs) for the matching polytope power edge-arrival prophet matching and posted-price mechanisms. Under adversarial edge arrival, optimal selectability is bounded in [0.344, 0.4] for general graphs and [0.349, 0.4] for bipartite graphs, while Ezra et al.'s scheme stops at 0.361. What are the exact optimal constants?

## Formulation

Let G = (V, E) be a graph and x in P_match(G) = {x in [0, 1]^E : ∑_{e∋v} x_e ≤ 1 for all v} be a fractional matching. Each edge e is independently active (A_e = 1) with probability x_e, and edges arrive in an order chosen by an oblivious adversary. Upon observing an active edge e, an OCRS irrevocably decides whether to add e to a valid matching M ⊆ E. The scheme is c-selectable if P[e in M | A_e = 1] ≥ c for every edge e in E.

$$
0.344 \le c_{\mathrm{gen}}^* \le 0.4,\qquad 0.349 \le c_{\mathrm{bip}}^* \le 0.4,\qquad \mathbb{P}[e \in M \mid A_e = 1] \ge c\ \forall e \in E.
$$

Determine the exact optimal adversarial selectability constants c_gen^* in [0.344, 0.4] for general graphs and c_bip^* in [0.349, 0.4] for bipartite graphs, decide whether c_bip^* equals 0.4, and determine whether bipartite graphs admit strictly higher adversarial selectability than general graphs.

## What the evidence establishes

- **Feldman et al. · 1 Aug 2015** · [Section 1, pp. 1–2 and 8, p. 2](<https://arxiv.org/pdf/1508.00142v1#page=2>) — Introduces Online Contention Resolution Schemes and establishes constant-selectable schemes for matroids, matchings, and knapsack polytopes.
- **Ezra et al. · 23 Feb 2020** · [Section 1, p. 7, and Section 7, p. 18, p. 18](<https://arxiv.org/pdf/2002.09807v1#page=18>) — Achieves 0.337 selectability for adversarial edge-arrival matching OCRSs and prophet matching inequalities, posing tight constants as an open problem.
- **MacRury et al. · 15 Sept 2022** · [Theorems 2.4 and 2.6, pp. 10 and 14, p. 10](<https://arxiv.org/pdf/2209.07520v1#page=10>) — Raises adversarial matching OCRS selectability to 0.344 (general) and 0.349 (bipartite) while proving Ezra et al.'s scheme cannot exceed 0.361 against the 0.4 universal upper bound.

Random-order contention resolution schemes (RCRSs, bounded above by 1/2 on bipartite graphs) and vertex-arrival matching models are distinct from adversarial edge-arrival OCRSs.

## Source

Calum MacRury, Will Ma, Nathaniel Grammel · [On (Random-order) Online Contention Resolution Schemes for the Matching Polytope of (Bipartite) Graphs](<https://arxiv.org/pdf/2209.07520v1#page=10>) · arXiv 2209.07520v1 · Section 1, p. 2, and Theorems 2.4 and 2.6, pp. 10 and 14.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-655) · [All questions](../../../README.md)
