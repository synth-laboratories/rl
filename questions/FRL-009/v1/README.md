# Can one trajectory reveal the mixing rate?

FRL-009 · Revision 1 · Open question · [FrontierRL](https://frontierrl.vercel.app/questions/frl-009.html)

Markov chains › Mixing rates · One trajectory · Relative error

How does the length of a trajectory needed for relative precision depend on accuracy and on the least likely state?

## Formulation

Observe one trajectory of an unknown finite ergodic chain from an arbitrary initial law. Write π⋆ for its smallest stationary mass. The pseudo-spectral gap uses time reversal under the stationary law, denoted by a star. Here γ is the absolute spectral gap of the reversible product and j ranges over positive integers.

$$
\gamma_{\rm ps}(P)=\max_{j\in\mathbb N_{>0}}\frac{\gamma((P^j)^*P^j)}{j}
$$

Match upper and lower bounds for an estimate within relative error ε with probability at least 1 − δ, tracking the joint dependence on ε and π⋆. State how the number of states and the pseudo-spectral gap enter.

## What the evidence establishes

- **Wolfer & Kontorovich · 4 Aug 2023** · [§1.2 · main contributions, p. 3](<https://arxiv.org/pdf/2209.00175v3#page=3>) — The paper distinguishes constant-factor estimation, arbitrary relative precision and additive error.
- **Wolfer & Kontorovich · 4 Aug 2023** · [Theorem 2.3, p. 12](<https://arxiv.org/pdf/2209.00175v3#page=12>) — For arbitrary relative accuracy its sufficient trajectory length scales, up to logs, as the inverse of π⋆ times the inverse cube of the gap and ε⁻².

A constant-factor estimate controls a different accuracy regime. Results for additive errors can deteriorate near slowly mixing chains.

## Source

Geoffrey Wolfer, Aryeh Kontorovich · [Improved Estimation of Relaxation Time in Non-reversible Markov Chains](<https://arxiv.org/pdf/2209.00175v3#page=13>) · arXiv 2209.00175v3 · Open problem 2.1, p. 13.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrl.vercel.app/results#frl-009) · [All questions](../../../README.md)
