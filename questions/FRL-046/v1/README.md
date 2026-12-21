# Can one trajectory give exponential tails without reversibility?

FRL-046 · Revision 1 · Answered · Posed 16 Oct 2023 · [FrontierRL](https://frontierrltheory.com/questions/frl-046.html)

Markov chains › Concentration · Nonreversible dynamics · Tail probability

Successive observations from a fixed policy are correlated. Can a single number computed from its transition law tell us how unlikely a large error in the average reward is, even if the chain looks different backwards?

## Formulation

Consider an irreducible finite Markov chain with transition matrix P and stationary law μ. On mean-zero functions with the μ-weighted Euclidean norm, let η be the smallest singular value of I − P. Its reciprocal is the relaxation time used here. Observe n consecutive states and average a centered function f bounded in absolute value by one.

$$
\Pr_\mu\!\left(\left|\frac{1}{n}\sum_{t=1}^n f(X_t)\right|\ge u\right)\le 2\exp(-c n\eta u^2)
$$

Can one obtain a Chernoff-type bound using this relaxation time? The display gives the stationary, bounded-observation case with a deviation u between zero and one and an absolute positive constant c.

## What the evidence establishes

- **Chatterjee · 4 Jan 2025** · [Theorem 1.2, p. 2](<https://arxiv.org/pdf/2310.10876v3#page=2>) — The root mean squared error of a stationary empirical average is bounded in terms of the relaxation time. That estimate alone gives a polynomial tail by Chebyshev’s inequality.
- **Huang & Li · 9 Aug 2024** · [Theorem 2.4, p. 5](<https://arxiv.org/pdf/2408.04930v1#page=5>) — Huang and Li obtain an exponential tail bound via the iterated Poincaré gap. Their first version states a restriction on the gap.
- **Huang & Li · 6 Oct 2025** · [Section 1, comparison of gaps, p. 2](<https://arxiv.org/pdf/2408.04930v4#page=2>) — The authors identify their gap with Chatterjee’s singular-value gap and describe the independent origin of their work.
- **Huang & Li · 6 Oct 2025** · [Corollary 2.3 and Theorem 2.4, p. 7](<https://arxiv.org/pdf/2408.04930v4#page=7>) — The revised moment bound gives a Bernstein-type tail with the gap in the exponent. A density factor accounts for a nonstationary start.

The display is a bounded, stationary specialization of the published inequality. It controls averages under a fixed transition rule. A policy changing during training can generate a different law, and the bound does not estimate the gap from samples.

## Source

Sourav Chatterjee · [Spectral Gap of Nonreversible Markov Chains](<https://arxiv.org/pdf/2310.10876v1#page=9>) · arXiv 2310.10876v1 · Section 1.9, concentration of empirical averages, p. 9.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-046) · [All questions](../../../README.md)
