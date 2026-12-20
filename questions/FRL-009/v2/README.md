# How many observations suffice to estimate the pseudo-spectral gap?

FRL-009 · Revision 2 · Open question · Posed 1 Sept 2022 · [FrontierRL](https://frontierrltheory.com/questions/frl-009.html)

Markov chains › Pseudo-spectral gap · One trajectory · Relative error

How does the length of a trajectory needed for relative precision depend on accuracy and on the least likely state?

## Formulation

Observe one trajectory of an unknown irreducible, aperiodic Markov chain on d states, from an arbitrary initial law. Write π⋆ for the minimum stationary mass and use a star for time reversal under the stationary law. The reversible product is positive semidefinite. Its gap γ is one minus the second largest eigenvalue, counting multiplicity.

$$
\gamma_{\rm ps}(P)=\max_{j\in\mathbb N_{>0}}\frac{\gamma((P^j)^*P^j)}{j}
$$

How many observations suffice in the worst case to estimate γ_ps to within ε times its true value, with probability at least 1 − δ? Determine the joint dependence on d, π⋆, γ_ps and ε, distinguishing logarithmic factors.

## What the evidence establishes

- **Wolfer & Kontorovich · 4 Aug 2023** · [Theorem 2.2 and equation (13), p. 11](<https://arxiv.org/pdf/2209.00175v3#page=11>) — A constant-factor estimate takes order 1/(π⋆ γ_ps) observations up to logarithmic factors. The proof controls the larger of the estimate-to-truth ratio and its reciprocal by six.
- **Wolfer & Kontorovich · 4 Aug 2023** · [Theorem 2.3, p. 12](<https://arxiv.org/pdf/2209.00175v3#page=12>) — For general relative accuracy, a sufficient length is of order 1/(π⋆ γ_ps³ ε²) up to logarithmic factors, including the confidence dependence.
- **Wolfer & Kontorovich · Jun 2019** · [Theorem 4, p. 7](<https://proceedings.mlr.press/v99/wolfer19a/wolfer19a.pdf#page=7>) — A symmetric hard family gives a lower bound of order d log(1/(dδ))/(γ_ps ε²) for d ≥ 4, ε below 1/4, δ below 1/(8d) and γ_ps below 1/8. This leaves the effect of very small π⋆ at fixed d unresolved.

The target is the pseudo-spectral gap itself. Estimating total variation mixing time or estimating a gap to additive accuracy can require different information.

## Source

Geoffrey Wolfer, Aryeh Kontorovich · [Improved Estimation of Relaxation Time in Non-reversible Markov Chains](<https://arxiv.org/pdf/2209.00175v3#page=13>) · arXiv 2209.00175v3 · Open problem 2.1, p. 13.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-009) · [All questions](../../../README.md)
