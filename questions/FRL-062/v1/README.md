# Can a constrained learner save a factor of the effective horizon?

FRL-062 · Revision 1 · Open question · Posed 2 Jul 2025 · [FrontierRL](https://frontierrltheory.com/questions/frl-062.html)

Planning › Constrained control · Linear MDP with a simulator · Transition queries

A policy must earn a high reward and meet a second target. How many simulated transitions can the learner save if a small shortfall is allowed?

## Formulation

Use a discounted linear MDP with known start law, known reward r and constraint signal c in [0,1], and unknown transitions. All three are linear in known d-dimensional features with compact spanning image. Query any state and action for an independent next state. Use unnormalized expected returns, H = 1/(1−γ), threshold b and known positive margin ζ = max Vc − b. Allow randomized policies and initial mixtures. Require reward within ε of the optimum subject to Vc ≥ b.

$$
\widetilde O\bigl(d^2H^5/(\varepsilon^2\zeta^2)\bigr),\quad\widetilde O(d^2H^3/\varepsilon^2)
$$

Can the first budget ensure Vc ≥ b, and the second Vc ≥ b−ε? Assess the two guarantees separately at confidence 1−δ, with ε positive and at most one. Both compare against exact feasibility.

## What the evidence establishes

- **Vaswani et al. · 19 Nov 2022** · [Theorems 2–3, pp. 6–7, p. 6](<https://arxiv.org/pdf/2206.06270v2#page=6>) — Tabular algorithms attain these horizon powers with a cost proportional to the number of state-action pairs.
- **Liu et al. · Feb 2026** · [Corollary 9, p. 11](<https://raw.githubusercontent.com/mlresearch/v313/main/assets/liu26b/liu26b.pdf#page=11>) — In the linear model the reported strict and relaxed upper bounds have H⁶ and H⁴ respectively.
- **Liu et al. · Feb 2026** · [Theorem 10 and Section 4.6, p. 12](<https://raw.githubusercontent.com/mlresearch/v313/main/assets/liu26b/liu26b.pdf#page=12>) — The conference version reports an H⁵ strict lower bound and discusses why reusing samples for changing objectives is difficult.
- **Liu et al. · Feb 2026** · [Appendix E, hard instance, p. 41](<https://raw.githubusercontent.com/mlresearch/v313/main/assets/liu26b/liu26b.pdf#page=41>) — The displayed signal (b+ζ)(1−γ)/γ can exceed one near the upper end of the stated threshold range. The full range needs qualification.

These are upper-bound targets. Their formulation does not require a matching lower bound throughout the parameter range.

## Source

Xingtu Liu, Lin F. Yang, Sharan Vaswani · [Sample Complexity Bounds for Linear Constrained MDPs with a Generative Model](<https://raw.githubusercontent.com/mlresearch/v313/main/assets/liu26b/liu26b.pdf#page=12>) · ALT 2026 · Sections 4.6 and 5, pp. 12–13, p. 12.

[Original formulation · 2025 preprint, p. 8](<https://arxiv.org/pdf/2507.02089v1#page=8>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-062) · [All questions](../../../README.md)
