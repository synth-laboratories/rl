# How large is the statistical capacity of A* search performance?

FRL-306 · Revision 1 · Open question · Posed 20 May 2022 · [FrontierRL](https://frontierrltheory.com/questions/frl-306.html)

Planning › Heuristic learning capacity · Real-weight path planning · Pseudo-dimension

A learned cost-to-go table steers A* through a graph. The authors ask how sharply one can bound the capacity of the resulting class of search performance functions across varying graph instances.

## Formulation

Take all feasible instances x on a common set V of n vertices with one fixed goal t. An instance has a simple directed graph, arbitrary nonnegative real edge costs and a start s distinct from t with a directed path to t. Let Aρ be Algorithm 2, A* with reopening, one fixed tie order on V and a real heuristic table ρ shared across instances. Fix a utility u valued in [0,1] that depends only on x and the complete history of the search’s open and closed vertex lists and parent pointers. Write uρ(x)=u(x,Aρ(x)). Its pseudo-dimension is the largest count of instances xᵢ with thresholds tᵢ such that varying ρ realizes all binary vectors of comparisons 1{uρ(xᵢ)≥tᵢ}. The heuristic table is arbitrary and may overestimate true costs.

$$
D(n):=\sup_u\operatorname{Pdim}\{u_\rho:\rho\in\mathbb R^n\},\quad\Omega(n)\le D(n)\le O(n^2\log n)
$$

What is the sharp asymptotic order of the worst-case pseudo-dimension D(n)? The supremum over bounded utility functions expresses the authors’ general upper–lower gap. Each u is fixed across instances and heuristic tables. The answer concerns generalization of search performance from independently sampled task instances.

## What the evidence establishes

- **Sakaue & Oki · Dec 2022** · [Theorem 2 and Theorem 5 on p. 7, p. 6](<https://proceedings.neurips.cc/paper_files/paper/2022/file/136b9a13861308c8948cd308ccd02658-Paper-Conference.pdf#page=6>) — The upper bound applies to every bounded utility function in this model. The lower bound exhibits n−4 shatterable unweighted graph instances with returned path length as the utility, which can be rescaled to [0,1].
- **Sakaue & Oki · Dec 2022** · [Theorem 4, p. 7](<https://proceedings.neurips.cc/paper_files/paper/2022/file/136b9a13861308c8948cd308ccd02658-Paper-Conference.pdf#page=7>) — For edge weights restricted to integers between zero and W, the upper bound improves to O(n log(nW)), nearly matching the lower bound when W is polynomial in n.
- **Futuhi & Sturtevant · 17 Feb 2026** · [Theorem 2 and Remarks on upper bounds, Assumption 4 on p. 4, p. 5](<https://arxiv.org/pdf/2509.22626v2#page=5>) — Equal-cost graphs admit O(n log n) pseudo-dimension. A pattern-database heuristic using an abstract graph with m vertices yields O(m log n). The general upper bound for unrestricted real weights remains O(n² log n).

Restricting heuristic admissibility, cost precision, or the utility to a particular surrogate changes the capacity problem.

## Source

Shinsaku Sakaue, Taihei Oki · [Sample Complexity of Learning Heuristic Functions for Greedy-Best-First and A* Search](<https://proceedings.neurips.cc/paper_files/paper/2022/file/136b9a13861308c8948cd308ccd02658-Paper-Conference.pdf#page=8>) · NeurIPS 2022 · Section 5 and Section 6 on p. 10, p. 8.

[Original formulation · May 2022 preprint, p. 9](<https://arxiv.org/pdf/2205.09963v1#page=9>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-306) · [All questions](../../../README.md)
