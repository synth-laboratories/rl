# What geometric conditions separate T^(−1/2) from T^(−1/3) rates in bandit-feedback Blackwell approachability, and what tight enlargement is achievable with non-monotone approximation oracles?

FRL-716 · Revision 1 · Open question · Adapted from the formulation of 6 Feb 2025 · [FrontierRL](https://frontierrltheory.com/questions/frl-716.html)

Exploration › Blackwell approachability · Bandit vector feedback and non-monotone approximation-oracle games · Approachability rate and target enlargement

Full-information Blackwell approachability attains optimal O(T^(−1/2)) rates adaptively, yet under bandit vector feedback general algorithms stall at O(T^(−1/3)) without a geometric characterization of when Õ(T^(−1/2)) holds. Likewise, approximation-oracle approachability is solved only under monotone downward-closed targets, leaving general convex targets and unknown-dynamics Markov games open.

## Formulation

Consider a repeated vector-valued game with player action set X, adversary set Y, bounded bilinear vector payoff u : X × Y → ℝ^d, and closed convex approachable target S ⊂ ℝ^d. Under bandit vector feedback, u is unknown and the player observes only u(x_t, y_t). Under approximation-oracle access, the player accesses X only via an α_X-approximate linear optimization oracle without assuming monotone preferences or downward-closed targets.

$$
\mathrm{dist}\!\left(\frac{1}{T}\sum_{t=1}^T u(x_t,y_t),\ S\right)=\widetilde{O}(T^{-1/2})\ \text{vs.}\ \Theta(T^{-1/3}),\qquad S'\supseteq S\text{ for non-monotone }S.
$$

Under bandit vector feedback with unknown payoff map u, what necessary and sufficient geometric and observability conditions on (u, S) separate Õ(T^(−1/2)) from Θ(T^(−1/3)) approachability rates, and what is the sharp scaling in d and |X|? Given only an α_X-approximation oracle over X without monotone preferences, what is the tightest enlargement S' of a general convex target S approachable at rate O(T^(−1/2))?

## What the evidence establishes

- **Mannor et al. · 25 May 2011** · [Section 3, Theorem 9, p. 8, and Section 4, Theorem 13, p. 10, p. 8](<https://arxiv.org/pdf/1105.4995v1#page=8>) — Characterizes approachability under partial monitoring via set-valued payoff ambiguity and attains O(T^(−1/3)) convergence rates without sharp geometric separation from T^(−1/2).
- **Mannor et al. · 10 Feb 2014** · [Section 4, Theorem 9 & Discussion, pp. 8–9, p. 8](<https://arxiv.org/pdf/1402.2043v1#page=8>) — Establishes approachability in unknown games under bandit vector feedback at rate O(T^(−1/3)), leaving exact conditions for Õ(T^(−1/2)) rates open.
- **Kwon · 8 Sept 2020** · [Section 4, Theorems 4.1–4.2, pp. 9–10, p. 9](<https://arxiv.org/pdf/2009.03831v1#page=9>) — Introduces refined O(T^(−1/2)) full-information approachability algorithms with applications to global-cost regret minimization.
- **Kwon & Ziliotto · 9 Mar 2023** · [Section 3, Theorem 3.1, p. 5, Section 4, Theorem 4.5, p. 11, and Section 5, p. 12, p. 11](<https://arxiv.org/pdf/2303.04956v1#page=11>) — Extends approachability to time-dependent outcome functions and applies it to absorbing games with known dynamics, leaving unknown-transition vector Markov games open.
- **Garber & Massalha · 6 Feb 2025** · [Section 1, pp. 1–3, and Section 3, Theorem 2, p. 6, p. 6](<https://arxiv.org/pdf/2502.03919v1#page=6>) — Proves O(T^(−1/2)) approachability to downward-closed scaled targets using approximation oracles under monotone preferences, leaving general non-monotone convex targets open.
- **Kwon · 11 Nov 2026** · [Section 4, Theorem 4.6, p. 13, and Section 12, p. 33, p. 33](<https://arxiv.org/pdf/2612.35471v1#page=33>) — Unifies parameter-free adaptive Blackwell-like algorithms under full vector feedback, highlighting open extensions beyond exact full-information oracles.

Full-information approachability algorithms, specialized regret-orthant reductions, approximation-oracle guarantees restricted to downward-closed monotone sets, or known-transition absorbing games do not resolve these questions.

## Source

Dan Garber, Mhna Massalha · [Blackwell's Approachability with Approximation Algorithms](<https://arxiv.org/pdf/2502.03919v1#page=6>) · arXiv 2502.03919v1 · Section 1, pp. 1–3, and Section 3, Theorem 2, p. 6.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-716) · [All questions](../../../README.md)
