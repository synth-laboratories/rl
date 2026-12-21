# Can a few robots take optimal routes through any grid maze?

FRL-075 · Revision 1 · Conjecture · Posed 8 May 2026 · [FrontierRL](https://frontierrltheory.com/questions/frl-075.html)

Planning › Parameterized grid planning · Worst-case grid subgraph · Exact total travel

A small group of robots can be routed with minimum total travel on a rectangle or a discretized simple polygon. Does a larger map still cost only polynomial time when it can have arbitrary holes or missing connections?

## Formulation

The input is an explicit finite subgraph G of the two-dimensional nearest-neighbor square lattice, a nonnegative integer move budget L and k labeled robots with distinct starting cells and distinct goal cells. At each synchronous step, a robot may wait or move over one edge in G. Robots may neither share a vertex at a time step nor traverse an edge in opposite directions in the same step. A schedule succeeds once all robots simultaneously occupy their own goal cells. Its cost is the total number of edge moves across all robots, so waiting is free. Decide whether a successful schedule of cost at most L exists. The map and all placements are known before planning.

$$
\text{decision time}\ \le\ f(k)N^c
$$

Does a computable function f and a constant c independent of k give this bound for every instance of input length N? The original question includes grids with obstacles and planar graphs. This entry uses the total-travel variant on arbitrary subgrids, the first graph class in the later authors’ affirmative conjecture.

## What the evidence establishes

- **Eiben et al. · 9 Jun 2023** · [Theorem 18, p. 11](<https://drops.dagstuhl.de/storage/00lipics/lipics-vol258-socg2023/LIPIcs.SoCG.2023.28/LIPIcs.SoCG.2023.28.pdf#page=11>) — The earlier paper solved the full rectangle case with the number of robots as parameter. Section 5 also asks about grids with obstacles and planar graphs.
- **Deligkas et al. · Jul 2024** · [Theorems 2 and 3, p. 3](<https://drops.dagstuhl.de/storage/00lipics/lipics-vol297-icalp2024/LIPIcs.ICALP.2024.53/LIPIcs.ICALP.2024.53.pdf#page=3>) — Exact planning is fixed-parameter tractable in the number of robots together with graph treewidth. The paper also gives an additive approximation whose parameter is the number of robots alone.
- **Deligkas et al. · 1 Jul 2026** · [Theorem 1, p. 3](<https://drops.dagstuhl.de/storage/00lipics/lipics-vol374-icalp2026/LIPIcs.ICALP.2026.75/LIPIcs.ICALP.2026.75.pdf#page=3>) — Exact planning is fixed-parameter tractable in the number of robots on graphs obtained by discretizing hole-free simple polygons, including irregular corridor layouts.
- **Berg et al. · 28 Oct 2026** · [Section 5.2, Theorem 14, p. 8](<https://arxiv.org/pdf/2603.16510v2#page=8>) — A later algorithm improves the robot-count dependence for exact planning on full rectangular grid graphs.

Minimizing the last arrival time, allowing multi-edge slides in one move, or bounding the grid width as another parameter changes the question.

## Source

Argyrios Deligkas, Eduard Eiben, Robert Ganian, Iyad Kanj · [Coordinated Motion Planning Is FPT on Discretized Simple Polygons](<https://drops.dagstuhl.de/storage/00lipics/lipics-vol374-icalp2026/LIPIcs.ICALP.2026.75/LIPIcs.ICALP.2026.75.pdf#page=10>) · ICALP 2026 · Section 4, open question (ii) and affirmative conjecture, p. 10.

[Original formulation · May 2026 preprint, p. 34](<https://arxiv.org/pdf/2605.07570v1#page=34>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-075) · [All questions](../../../README.md)
