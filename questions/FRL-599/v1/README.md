# Can two-player zero-sum mean-payoff games and tropical linear feasibility be solved in polynomial time?

FRL-599 · Revision 1 · Open question · Adapted from the formulation of 2 Aug 2013 · [FrontierRL](https://frontierrltheory.com/questions/frl-599.html)

Planning › Mean-payoff games · Tropical linear feasibility · Worst-case runtime

Two-player zero-sum mean-payoff games lie in NP intersect co-NP and are polynomial-time equivalent to checking feasibility of a tropical linear inequality system. Does a worst-case polynomial-time algorithm exist?

## Formulation

A finite two-player deterministic mean-payoff game is a directed bipartite graph G=(V_Max ⊔ V_Min, E, w) with n vertices, m edges, and integer edge weights w:E→ℤ encoded in binary with maximum magnitude W. Starting at a vertex v₀, Max and Min alternate choosing outgoing edges to form an infinite path, with Max maximizing and Min minimizing lim inf_{T→∞} (1/T) ∑_{t=1}^T w(eₜ). Equivalently, in the max-plus semiring (ℝ∪{−∞}, ⊕=max, ⊙=+), decide whether a system A⊙x ≤ B⊙x admits a finite solution.

$$
\mathrm{Time}(n,m,\log W)\le \mathrm{poly}(n,m,\log W)\quad \Longleftrightarrow\quad \exists x\in\mathbb{R}^d:\ A\odot x\le B\odot x.
$$

Does there exist a deterministic algorithm running in time polynomial in (n, m, log W) that decides whether Max can force a nonnegative mean payoff from a given starting vertex in every finite mean-payoff game (equivalently, decides tropical linear feasibility)?

## What the evidence establishes

- **Akian et al. · 9 Jun 2011** · [Theorem 3.1 and Section 1, pp. 1–4, p. 3](<https://arxiv.org/pdf/0912.2462v3#page=3>) — Establishes an exact polynomial-time equivalence between mean-payoff games and tropical linear feasibility.
- **Allamigeon et al. · 21 Dec 2014** · [Section 1, pp. 1–3, and Section 5, p. 1](<https://arxiv.org/pdf/1308.0454v2#page=1>) — Develops a tropical simplex method linking strongly polynomial linear programming directly to mean-payoff games, while worst-case polynomial solvability remains open.

Pseudo-polynomial algorithms scaling with W and subexponential algorithms scaling with 2^(O(√(n log n))) do not resolve the question. Both weakly polynomial poly(n,m,log W) and strongly polynomial poly(n,m) algorithms would settle the problem affirmatively.

## Source

Xavier Allamigeon, Pascal Benchimol, Stéphane Gaubert, Michael Joswig · [Tropicalizing the simplex algorithm](<https://arxiv.org/pdf/1308.0454v2#page=1>) · arXiv 1308.0454v2 · Section 1, Introduction, pp. 1–3.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-599) · [All questions](../../../README.md)
