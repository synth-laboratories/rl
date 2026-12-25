# What is the optimal anytime single-call last-iterate convergence rate for constrained stochastic monotone variational inequalities?

FRL-657 · Revision 1 · Open question · Adapted from the formulation of 14 Sept 2026 · [FrontierRL](https://frontierrltheory.com/questions/frl-657.html)

Optimization › Monotone variational inequalities · Constrained single-call stochastic oracle · Anytime last-iterate rate

With a two-point variance-reduced oracle, anytime stochastic monotone variational inequalities achieve the optimal O(t^(−1/2)) last-iterate rate. With a realistic single-call oracle (one noisy sample per step), September 2026 Halpern anchoring improved the constrained anytime rate from O(t^(−1/5)) to O(t^(−1/4)). Can single-call methods reach O(t^(−1/2))?

## Formulation

Let Z ⊆ R^d be a closed convex feasible set and F from Z to R^d be a monotone, L-Lipschitz operator with nonempty solution set Z^* (capturing constrained convex-concave games and primal-dual saddle points). At each step t ≥ 1, a single-call stochastic first-order oracle takes one query z_t in Z and returns one independent unbiased estimate g_t = F(z_t) + ξ_t with conditionally bounded variance σ² (no two-point common-randomness queries). Measure anytime last-iterate error by expected gradient-mapping norm E[||G_η(z_t)||_2] or restricted gap.

$$
\Omega\!\left(\frac{\sigma}{\sqrt{t}}\right) \le \inf_{\text{1-call}}\sup_{(F,\mathcal{Z})} \mathbb{E}\bigl[\|\mathcal{G}_\eta(z_t)\|_2\bigr] \le O\!\left(t^{-1/4}\right)\qquad \forall t \ge 1.
$$

For constrained L-Lipschitz monotone variational inequalities without strong monotonicity or cocoercivity, determine the exact optimal anytime last-iterate convergence rate achievable with a single-call stochastic oracle—specifically whether Õ(t^(−1/2)) (or any rate faster than t^(−1/4)) is attainable or whether single-call noise enforces a strictly slower last-iterate floor.

## What the evidence establishes

- **Cai et al. · 20 Apr 2022** · [Section 1, pp. 1–3, p. 3](<https://arxiv.org/pdf/2204.09228v1#page=3>) — Establishes the tight O(1/√T) deterministic last-iterate convergence rate of extragradient and OGDA for constrained monotone variational inequalities.
- **Kim & Alacaoglu · 14 Sept 2026** · [Abstract, p. 1, and Section 1, pp. 3–4, p. 3](<https://arxiv.org/pdf/2609.15257v1#page=3>) — Proves an anytime O(t^(−1/4)) last-iterate rate for constrained single-call stochastic Halpern anchoring while contrasting it with O(t^(−1/2)) for two-point variance reduction.

Average-iterate guarantees already match O(t^(−1/2)), deterministic (σ = 0) extragradient is tight at O(t^(−1/2)) and Halpern at O(t^(−1)), and multi-point variance-reduction oracles are excluded because online game players cannot replay opponents' randomness.

## Source

Jun-Hyun Kim, Ahmet Alacaoglu · [Improving the Last-Iterate Guarantees of Anytime Algorithms for Stochastic Monotone Variational Inequalities](<https://arxiv.org/pdf/2609.15257v1#page=3>) · arXiv 2609.15257v1 · Section 1, pp. 1–4, p. 3.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-657) · [All questions](../../../README.md)
