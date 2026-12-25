# Can single-loop unregularized Nash learning from human feedback achieve optimal last-iterate sample complexity with degenerate-support equilibria?

FRL-630 · Revision 1 · Open question · Adapted from the formulation of 1 Dec 2023 · [FrontierRL](https://frontierrltheory.com/questions/frl-630.html)

Optimization › Preference alignment · Unregularized bandit NLHF · Last-iterate duality gap

KL-regularized Nash learning from human feedback converges rapidly in the last iterate to a full-support regularized equilibrium, while unregularized self-play guarantees hold only for historical averages. Can a single-loop O(1)-memory algorithm match the Õ(A/ε²) average-iterate rate in the last iterate without regularization?

## Formulation

Let Y be a finite response space of size A and P(y, y') in [0, 1] be a general skew-symmetric preference oracle with P(y, y') + P(y', y) = 1, possibly non-transitive and admitting non-unique or boundary Nash equilibria whose support is strictly smaller than Y. Over T online rounds, a single-loop algorithm with O(1) policy memory (no replay buffer or uniform averaging over past iterates) draws comparison pairs (y_t, y'_t) from its current policy π_t in Δ(Y) and observes Bernoulli(P(y_t, y'_t)). Evaluate the unregularized last-iterate duality gap DualityGap(π_T) = max_{y in Y} P(y, π_T) − 1/2.

$$
\mathbb{E}\bigl[\mathrm{DualityGap}(\pi_T)\bigr] = \mathbb{E}\!\left[\max_{y\in\mathcal{Y}} \mathcal{P}(y, \pi_T) - \frac{1}{2}\right] \le \widetilde{O}\!\left(\sqrt{\frac{A}{T}}\right).
$$

For arbitrary unregularized preference matrices including degenerate boundary Nash equilibria, does there exist a single-loop O(1)-memory bandit-feedback algorithm achieving the displayed Õ(√(A/T)) last-iterate duality gap uniformly without problem-dependent condition numbers, or is there a strict statistical separation between last-iterate and average-iterate sample complexity?

## What the evidence establishes

- **Munos et al. · 1 Dec 2023** · [Section 7.2, p. 11, and Section 9, p. 19, p. 11](<https://arxiv.org/pdf/2312.00886v1#page=11>) — Introduces Nash Learning from Human Feedback and proves last-iterate convergence for KL-regularized Nash-MD, leaving unregularized finite-sample last-iterate rates open.
- **Swamy et al. · 8 Jan 2024** · [Theorem 3.3, p. 6, and Section 5, p. 10, p. 6](<https://arxiv.org/pdf/2401.04056v1#page=6>) — Proves minimax-optimal average-iterate guarantees for unregularized Self-Play Preference Optimization without establishing last-iterate convergence.
- **Ye et al. · 11 Feb 2024** · [Sections 3–5 and Related Work, p. 15, p. 15](<https://arxiv.org/pdf/2402.07314v1#page=15>) — Establishes finite-sample guarantees for online iterative NLHF under KL regularization, relying on strong monotonicity from the regularization weight.
- **Zhou et al. · 9 Jul 2025** · [Theorem 1, p. 6, p. 6](<https://arxiv.org/pdf/2503.08942v3#page=6>) — Proves exact-gradient extragradient last-iterate convergence for tabular preference optimization, leaving stochastic bandit-feedback unregularized boundary equilibria open.

Positive KL regularization τ greater than 0 yields full-support strongly monotone games and solves a biased objective. Outputting a uniform mixture over all T historical checkpoints violates the single-loop last-iterate requirement.

## Source

Rémi Munos, Michal Valko, Daniele Calandriello, Mohammad Gheshlaghi Azar, Mark Rowland, Zhaohan Daniel Guo, Yunhao Tang, Matthieu Geist, Thomas Mesnard, Andrea Michi, Marco Selvi, Sertan Girgin, Nikola Momchev, Olivier Bachem, Daniel J. Mankowitz, Doina Precup, Bilal Piot · [Nash Learning from Human Feedback](<https://arxiv.org/pdf/2312.00886v1#page=19>) · arXiv 2312.00886v1 · Section 7.2, p. 11, and Section 9, Conclusion and future work, p. 19.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-630) · [All questions](../../../README.md)
