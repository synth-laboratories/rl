# Does switching axes with positive probability make a walker revisit every site?

FRL-262 · Revision 1 · Conjecture · Posed 19 Dec 2020 · [FrontierRL](https://frontierrltheory.com/questions/frl-262.html)

Exploration › Exploration with memory · Infinite square grid · Almost-sure recurrence

A grid walker remembers the axis of its last departure from each square. Chan conjectured that any positive probability of switching axes on a visit makes this walker return to every square infinitely often, regardless of its starting memory.

## Formulation

On the infinite square lattice, initialize a single walker at the origin and give every vertex an arbitrary fixed label H or V. Fix an axis-switch probability q above zero and at most one. On each step, flip the label at the current vertex with probability q using a fresh coin. Then make one unit move in an independently chosen uniform direction along the axis indicated by that vertex's updated label. Retain the updated label for later visits and leave all other labels as they are. The labels store the choice of axis for the last departure. The probability in the question is over the walk's switch and direction coins for each specified initial labeling.

$$
\forall q\in(0,1],\ \forall\rho:\mathbb Z^2\to\{H,V\},\quad \mathbb P_{q,\rho}\!\left(\forall x\in\mathbb Z^2:\ X_t=x\text{ infinitely often}\right)=1
$$

Does the walker visit every square infinitely often, for each positive switch probability and every initial labeling? At q equal to one the axis always flips and the sign of each step is still random.

## What the evidence establishes

- **Chan · 6 May 2022** · [Section 1.1, Corollary 1.2 and Theorem 1.3, p. 2](<https://arxiv.org/pdf/2012.10811v3#page=2>) — For one walker and every fixed labeling, recurrence holds for q strictly between two fifths and two thirds. With independent uniform initial labels, recurrence holds for q strictly above one third up to and including one.
- **Chan et al. · 14 Jun 2021** · [Section 1.1, Theorems 1.2 and 1.3, with application on p. 3, p. 2](<https://arxiv.org/pdf/1809.04710v2#page=2>) — For switch probabilities strictly between zero and one, a distribution constructed from a wired spanning forest gives stationary scenery and a Brownian scaling limit. The conjecture concerns repeated visits to each site for every fixed initial labeling.
- **Bou-Rabee & Peres · 24 Aug 2026** · [Theorem 1.1, continues on p. 3, p. 2](<https://arxiv.org/pdf/2608.23545v1#page=2>) — A clockwise rotor walk on the square lattice with independent uniform initial arrows almost surely visits every site infinitely often. Its clockwise departures update full directions deterministically.

A rule that flips between whole directions rather than axes, or fixes the step sign at each vertex, changes the local transition mechanism.

## Source

Swee Hong Chan · [Recurrence of horizontal-vertical walks](<https://arxiv.org/pdf/2012.10811v3#page=26>) · arXiv 2012.10811v3 · Section 8.1, Conjecture 8.1, p. 26.

[Original formulation · 2020 preprint, p. 27](<https://arxiv.org/pdf/2012.10811v1#page=27>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-262) · [All questions](../../../README.md)
