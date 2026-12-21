# Can a few agents take optimal routes through any tree?

FRL-096 · Revision 1 · Conjecture · Posed 24 Apr 2024 · [FrontierRL](https://frontierrltheory.com/questions/frl-096.html)

Planning › Multiagent path finding · Labeled agents on trees · Exact makespan

Even on a tree, agents can block one another's routes. Can a planner find the fastest joint schedule while keeping the exponent of the input size independent of the number of agents?

## Formulation

The input is an explicitly given undirected tree T on n vertices and k labeled agents. Agent i starts at s_i and must finish at t_i. Starts are pairwise distinct, and destinations are pairwise distinct. In each synchronous step every agent may wait or move along one edge. Two agents may neither share a vertex at any integer time nor traverse an edge in opposite directions in the same step. Agents occupy vertices through the common end of the schedule, when all are simultaneously at their prescribed destinations. The makespan is the number of steps. The task is to return a schedule of minimum makespan or report infeasibility.

$$
\operatorname{time}(T,s,t)\le f(k)n^c\quad\text{for some computable }f\text{ and constant }c
$$

Does a single exact algorithm attain this bound for every tree and choice of starts and destinations? The authors conjecture that the number k of agents alone suffices as a parameter.

## What the evidence establishes

- **Deligkas et al. · May 2025** · [Theorem 1, p. 4](<https://web.archive.org/web/20251010215953id_/https://www.ifaamas.org/Proceedings/aamas2025/pdfs/p584.pdf#page=4>) — On arbitrary trees, an algorithm running in 2 raised to O(k²) times a polynomial in n finds a schedule at most O(k⁵) steps longer than the optimum.
- **Deligkas et al. · May 2025** · [Theorem 3, p. 7](<https://web.archive.org/web/20251010215953id_/https://www.ifaamas.org/Proceedings/aamas2025/pdfs/p584.pdf#page=7>) — Exact fixed-parameter optimization is possible for trees that have no degree-two vertices.
- **Geft · 25 Aug 2026** · [Theorem 11, p. 10](<https://drops.dagstuhl.de/storage/00lipics/lipics-vol388-esa2026/LIPIcs.ESA.2026.159/LIPIcs.ESA.2026.159.pdf#page=10>) — Minimum makespan is NP-hard on subdivided stars of depth three when the number of labeled agents is unrestricted.
- **Bentert et al. · 20 Nov 2026** · [Theorem 1, p. 4](<https://drops.dagstuhl.de/storage/00lipics/lipics-vol398-ipec2026/LIPIcs.IPEC.2026.20/LIPIcs.IPEC.2026.20.pdf#page=4>) — For transient agents that disappear upon reaching their destinations, the decision problem is fixed-parameter tractable in the number of agents plus the gap below a sequential routing bound.

The objective is the number of parallel steps until every agent is at its destination. It allows agents to visit a destination earlier and move again.

## Source

Argyrios Deligkas, Eduard Eiben, Robert Ganian, Iyad Kanj, M. S. Ramanujan · [Parameterized Algorithms for Multiagent Pathfinding on Trees](<https://web.archive.org/web/20251010215953id_/https://www.ifaamas.org/Proceedings/aamas2025/pdfs/p584.pdf#page=8>) · AAMAS 2025 · Concluding Remarks, p. 8.

[Original question · 2024 preprint, p. 33](<https://arxiv.org/pdf/2404.15950v1#page=33>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-096) · [All questions](../../../README.md)
