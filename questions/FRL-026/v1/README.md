# When can a sphere represent future states exactly?

FRL-026 · Revision 1 · Open question · Posed 4 Jan 2025 · [FrontierRL](https://frontierrltheory.com/questions/frl-026.html)

Successor representations › Contrastive learning · Paired observations · Exact representation

A contrastive learner tries to distinguish likely successors from unrelated states. When can it attain the ideal score and also spread successor vectors uniformly over a sphere?

## Formulation

Let X be the present observation and Y a successor. Fix a dimension d ≥ 2. Seek measurable maps φ and ψ into the unit sphere in d dimensions, with ψ(Y) uniformly distributed on the sphere under the marginal law of Y. For symmetric InfoNCE, which compares both directions of a pair, the target score is the log density ratio up to one additive constant.

$$
\frac{dP_{X,Y}}{d(P_X\otimes P_Y)}(x,y)=C\exp\!\left(\tau\phi(x)^\top\psi(y)\right)
$$

Which joint laws admit this identity almost everywhere under the product of the marginals, with global constants C and τ strictly positive? The display requires the joint law to have a density with respect to that product. Myers’s question points to the squared-distance identity in Equation 9.2. Here we specialize it to his spherical model in Equations 9.13–9.15.

## What the evidence establishes

- **Myers · 4 Jan 2025** · [Equations (9.13)–(9.15) and Theorem 9.2, p. 183](<https://www2.eecs.berkeley.edu/Pubs/TechRpts/2025/Archive/EECS-2025-2.pdf#page=183>) — The spherical model yields a formula for the divergence between the conditional successor law and its marginal, assuming the prescribed geometry and optimal score can coexist.
- **Park et al. · 14 Oct 2026** · [Assumptions 1 and 2, p. 5](<https://arxiv.org/pdf/2610.20409v1#page=5>) — The planning analysis assumes a Bayes-optimal score and a uniform spherical marginal. It supplies a use for the two conditions together.
- **Li et al. · 11 Oct 2026** · [Appendix I.1, p. 45](<https://arxiv.org/pdf/2610.15388v1#page=45>) — A Gaussian-mixture example has a log density ratio of infinite rank. The example exhibits an obstruction to finite-dimensional scores while leaving the full classification open.

Only the successor marginal must be uniform. The two encoders can differ. A temperature that changes with the current state, approximation in average loss or a Gaussian embedding law changes the problem.

## Source

Vivek Myers · [Structured Representations for Goal-Directed Decision Making](<https://www2.eecs.berkeley.edu/Pubs/TechRpts/2025/Archive/EECS-2025-2.pdf#page=191>) · UC Berkeley EECS · Revised report, January 2025 · Chapter 9, p. 173, limitations and future work, p. 191.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-026) · [All questions](../../../README.md)
