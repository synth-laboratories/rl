# Can a polynomial-time algorithm compute an ε-approximate Nash equilibrium of a two-player bimatrix game for some ε strictly below 1/3?

FRL-653 · Revision 1 · Open question · Adapted from the formulation of 25 Apr 2022 · [FrontierRL](https://frontierrltheory.com/questions/frl-653.html)

Planning › Algorithmic game theory · Two-player bimatrix games · Polynomial-time additive approximation

Computing an exact Nash equilibrium of a bimatrix game is PPAD-complete, and under ETH for PPAD no PTAS exists below some small constant ε_0. On the algorithmic side, SODA 2023 tightened the 15-year Tsaknakis–Spirakis bound from 0.3393 to 1/3 + δ. Can any polynomial-time algorithm strictly break 1/3?

## Formulation

Let (R, C) in [0, 1]^(n×n) × [0, 1]^(n×n) be a normalized two-player bimatrix game. A mixed strategy profile (x, y) in Δ_n × Δ_n is an ε-approximate Nash equilibrium if x^T R y ≥ max_i (R y)_i − ε and x^T C y ≥ max_j (x^T C)_j − ε. Let ε^* be the infimum of all ε greater than 0 for which an ε-approximate Nash equilibrium can be computed in poly(n) time for every normalized n×n bimatrix game.

$$
\varepsilon^* := \inf\bigl\{\varepsilon > 0 : \varepsilon\text{-}\mathrm{NE}(R, C) \in \mathsf{P}\bigr\},\qquad \varepsilon_0 \le \varepsilon^* \le \frac{1}{3}.
$$

Does there exist an absolute constant c greater than 0 and a polynomial-time algorithm computing a (1/3 − c)-approximate Nash equilibrium of every normalized n×n bimatrix game—and more generally what is the exact threshold ε^* and is constant-ε bimatrix Nash PPAD-hard without ETH?

## What the evidence establishes

- **Rubinstein · 14 Jun 2016** · [Section 1, pp. 1–2 and 8–9, p. 2](<https://arxiv.org/pdf/1606.04550v1#page=2>) — Proves that under the Exponential Time Hypothesis for PPAD, there is a small absolute constant ε_0 greater than 0 below which computing an ε-Nash equilibrium requires n^(log^(1−o(1)) n) time.
- **Deligkas et al. · 25 Apr 2022** · [Section 1, p. 2, and Section 6, p. 15, p. 15](<https://arxiv.org/pdf/2204.11525v1#page=15>) — Lowers the best polynomial-time additive approximation for bimatrix Nash equilibria to 1/3 + δ for every δ greater than 0, conjecturing that breaking 1/3 requires radically new ideas.

Quasipolynomial-time algorithms (such as Lipton–Markakis–Mehta's n^(O(log n / ε²))) and restricted game classes such as zero-sum or constant-rank games do not resolve general polynomial-time bimatrix approximability.

## Source

Argyrios Deligkas, Michail Fasoulakis, Evangelos Markakis · [A Polynomial-Time Algorithm for 1/3-Approximate Nash Equilibria in Bimatrix Games](<https://arxiv.org/pdf/2204.11525v1#page=15>) · arXiv 2204.11525v1 · Section 1, p. 2, and Section 6, p. 15.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-653) · [All questions](../../../README.md)
