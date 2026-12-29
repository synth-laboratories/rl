# What the level-spacing certificate checks

The Lean development works with a finite collection of mixing rows. Its main statement is `OrderFloors.robust_iff_stmt`. The players, their strategies and their trajectories enter through the mathematical reduction in the manuscript. They are outside the formal source.

## The objects

A row has a finite set of edges, a positive floor at each, an edge of minimum floor, a center level and a destination level on each edge. With $b$ gaps the levels are indexed from zero to $b$. The predicate `Valid` requires total floor at most one, destinations in range and designated edges strictly below and above the center. The designated edges need only straddle the center. For each row, $q_i$ equals one minus its total floor plus its smallest floor.

A feasible placement in `Spaced` has gaps summing to one, each at least $D$. Levels are their partial sums. Every row receives a probability law respecting its floors and realizing its center as a weighted mean of its destinations. The legal weights are positive on all the given edges because their floors are positive. Unused indices are irrelevant. Rows can share a center.

## The equivalence

For a set of $k$ rows, take $b=k+1$ and $D>0$. The predicate `Robust` asks for a placement for **every** valid choice of centers and destinations with the same edge sets, floor functions and marked cheapest edges. The law and placement may depend on that choice. `Budget` asks for the numerical inequalities
\[
 1+(b-|P|-|Q|)D\le\prod_{i\in P}q_i+\prod_{i\in Q}q_i
\]
for every two disjoint row subsets $P,Q$. The theorem `robust_iff` proves their equivalence given one valid template per row. For example one binary row centered at one with destinations zero and two and two floors $1/3$ is a valid template. Here $D=1/2$ satisfies every inequality, while $D=3/5$ already fails at two empty subsets.

* `allocate`, `envelope_bound` and `selected` construct simultaneous one-sided gap bounds. `merge_all` interpolates the actual affine mean constraints. The proof never requires the stronger one-sided gap inequalities to hold simultaneously in both directions.
* `simultaneous_spacing` proves sufficiency even for a specified number of gaps other than $k+1$, using the corresponding budget. It constructs laws, including when no probability is left after the floors.
* `ladders_valid` and `sharp_bound` give the reverse bound by rewiring the designated rows into opposite chains. Other rows can keep their original centers and destinations. The separate game example in the manuscript puts all remaining centers between the two chains.
* `balance`, `common_budget` and `common_threshold` prove the strict threshold for a common $q$. In particular two floors $\eta$ give $q=1-\eta$. Passing from the finite inequalities to the displayed maximum and minimum in the paper is elementary arithmetic carried out in prose.

## Remaining arguments

The subset graph, exit ranks, positional optimality, realizability in games, closedness and density arguments, covering list, delay, complexity reductions and checks of prior theorems are in prose. Neutral rows require no separation construction. Turning a mixing-row placement into a game solution uses Theorem 1 in the paper. Human technical review and priority remain pending.
