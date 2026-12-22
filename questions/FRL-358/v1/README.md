# Can a shortest-walk bandit avoid the extra square-root walk-length factor?

FRL-358 · Revision 1 · Open question · Posed 1 Apr 2025 · [FrontierRL](https://frontierrltheory.com/questions/frl-358.html)

Exploration › Aggregate bandit feedback · Repeated bounded walks · Realized regret

A learner repeatedly chooses a walk in a known directed network and sees its total loss. Can it match the regret of an algorithm that enumerates all walks while using time polynomial in the graph size?

## Formulation

Fix an explicitly given finite loopless directed graph G=(V,E), distinct source and sink vertices, and integer K with 1≤K≤|E|. Let W be the nonempty family of directed source-to-sink walks of length at most K, allowing repeated vertices and edges. In round t, an adaptive non-anticipating adversary chooses edge weights w_t(e)∈ℝ before the learner draws W_t∈W. The total loss w_t(W) is the sum of those edge weights along the walk, counting repetitions, and satisfies |w_t(W)|≤1 for every feasible walk. The learner knows G,K,T and δ∈(0,1) and observes only w_t(W_t). Define R_T=Σ_{t=1}^T w_t(W_t)−min_{W∈W}Σ_{t=1}^T w_t(W).

$$
\Pr\{R_T\le \widetilde O(\sqrt{K|E|T})\}\ge1-\delta
$$

Is there an algorithm with arithmetic time polynomial in |V|, |E|, K, T and log(1/δ) satisfying the displayed probability bound for every admissible graph, adaptive adversary, integer T≥1 and δ∈(0,1)? The logarithmic factors may depend only on these size and confidence parameters. The whole-walk loss normalization follows the source linear-bandit model. Loopless graphs and the arithmetic model are explicit conventions.

## What the evidence establishes

- **Maiti et al. · 2 Jul 2025** · [Appendix E.4, p. 42](<https://raw.githubusercontent.com/mlresearch/v291/main/assets/maiti25a/maiti25a.pdf#page=42>) — The authors obtain a polynomial-time high-probability regret bound of order K√(|E|T), up to logarithms, by treating walks as paths in a layered acyclic graph.
- **Zimmert & Lattimore · 28 Jun 2022** · [Theorem 6, Algorithm 3, p. 6](<https://proceedings.mlr.press/v178/zimmert22b/zimmert22b.pdf#page=6>) — The finite-action exponential-weights method with Kiefer–Wolfowitz exploration attains high-probability regret of order √(dT log(N/δ)) for N actions in d dimensions. Its direct implementation enumerates all actions.
- **Bacchiocchi et al. · 3 Nov 2026** · [Theorem 1 and Proposition 1, PDF p. 14, p. 12](<https://arxiv.org/pdf/2608.12231v3#page=12>) — For uniform fixed-size subsets of d items, a newer algorithm attains the same finite-action statistical rate in polynomial time. This resolves a sibling question of Maiti et al. for uniform subsets.
- **Wei · 16 Oct 2026** · [Theorem 13 and Section 9, p. 13](<https://arxiv.org/pdf/2610.17818v3#page=13>) — For general linear-bandit action sets an oracle-based Follow-the-Perturbed-Leader algorithm achieves square-root-in-T expected regret to a fixed comparator. Its high-probability guarantee remains unresolved in the same paper.

A different loss vector at each position in a walk would remove the sharing of edge weights across positions.

## Source

Arnab Maiti, Zhiyuan Fan, Kevin Jamieson, Lillian J. Ratliff, Gabriele Farina · [Efficient Near-Optimal Algorithm for Online Shortest Paths in Directed Acyclic Graphs with Bandit Feedback Against Adaptive Adversaries](<https://raw.githubusercontent.com/mlresearch/v291/main/assets/maiti25a/maiti25a.pdf#page=42>) · COLT 2025 · PMLR 291 · Appendix E.4, Shortest Walk in Directed Graphs, final question, p. 42.

[Original formulation · April 2025 preprint, p. 39](<https://arxiv.org/pdf/2504.00461v1#page=39>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-358) · [All questions](../../../README.md)
