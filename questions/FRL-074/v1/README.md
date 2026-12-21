# Can a grid planner beat a factor of 1.5 with fewer robots?

FRL-074 · Revision 1 · Open question · Posed 22 Jan 2022 · [FrontierRL](https://frontierrltheory.com/questions/frl-074.html)

Planning › Multi-agent grid routing · Random labeled placements · Makespan approximation

A square grid has many open cells, but several robots can still need the same passage at the same time. Can a fast planner take enough advantage of the open space to improve its guaranteed completion time?

## Formulation

Use an obstacle-free m by m grid with moves along the four grid directions. Let m grow through multiples of three and put m²/9 labeled robots on it. Draw the starting and goal placements independently and uniformly from assignments of distinct cells to the labels. In each round a robot waits or moves one edge. Two robots may neither end a round in the same cell nor swap adjacent cells in one round. The centralized planner receives both placements before planning. Its makespan is the number of rounds until all robots are at their own goal cells, and L* is the least makespan of any legal schedule for the same placements.

$$
\Pr\{L_{\rm alg}\le (3/2-\varepsilon)L_\star\}\longrightarrow 1
$$

Is there an algorithm running in polynomial time in the grid size that attains this bound for some fixed positive ε? The probability covers the random placements and any planner randomness. Fixing square grids and density exactly one ninth selects a concrete case of the authors’ question about lower density.

## What the evidence establishes

- **Guo & Yu · Jun 2022** · [Proposition 6, p. 4](<https://www.roboticsproceedings.org/rss18/p057.pdf#page=4>) — At any fixed positive density, with probability tending to one at least one robot must cross nearly two side lengths on a square grid. Even a planner with unlimited computation needs nearly that many rounds.
- **Guo & Yu · Jun 2022** · [Theorems 10 and 11, p. 5](<https://www.roboticsproceedings.org/rss18/p057.pdf#page=5>) — A polynomial-time planner finishes in at most about three side lengths on random square grids at densities up to one third, giving the asymptotic factor of 1.5 with high probability.
- **Guo & Yu · Oct 2024** · [Theorem 4.3, p. 14](<https://www.jair.org/index.php/jair/article/download/16299/27094#page=14>) — The extended journal analysis retains the polynomial-time factor of 1.5 on square grids at each fixed positive density up to one third.

Worst-case input placements, interchangeable goals, and arrivals revealed while the robots move each give different planning problems.

## Source

Teng Guo, Jingjin Yu · [Sub-1.5 Time-Optimal Multi-Robot Path Planning on Grids in Polynomial Time](<https://www.roboticsproceedings.org/rss18/p057.pdf#page=9>) · Robotics: Science and Systems 2022 · Section VII, better optimality at lower robot density, p. 9.

[Original formulation · January 2022 preprint, p. 10](<https://arxiv.org/pdf/2201.08976v1#page=10>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-074) · [All questions](../../../README.md)
