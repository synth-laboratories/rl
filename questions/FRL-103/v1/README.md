# Can adaptive control compete with the best safe policy?

FRL-103 · Revision 1 · Open question · Posed 28 Oct 2024 · [FrontierRL](https://frontierrltheory.com/questions/frl-103.html)

Learning theory › Safe adaptive control · Scalar linear dynamics · Regret against all safe control

The known square-root regret bound compares a learner with the best clipped linear rule. Schiffer and Janson ask whether the same rate is possible against the best safe controller, even if it uses time and the history.

## Formulation

From x₀ = 0, observe the scalar system xₜ₊₁ = axₜ + buₜ + wₜ for T known steps. The unknown a,b lie in a known positive rectangle. The noise is independent and identically distributed with a known mean-zero sub-Gaussian law, unit variance and bounded density. For known endpoints ℓ below zero and u above zero, each chosen action must satisfy axₜ+buₜ ∈ [ℓ,u]. A known initializer g satisfies ℓ+b/log T ≤ ax+bg(x) ≤ u−b/log T for each admitted a,b and x in [ℓ+F⁻¹(T⁻⁴),u+F⁻¹(1−T⁻⁴)], with F the noise distribution function. Total cost sums the known quadratic state and action costs at t = 0,…,T−1 and the same state cost at T.

$$
\mathrm{Reg}_T=L_T^{\mathrm{alg}}-\inf_{\pi\in\Pi_{\mathrm{safe}}(a,b)}\mathbb E L_T^\pi\ \le\ \widetilde O(\sqrt T)
$$

Can one learner guarantee both the displayed rate and safety at every step on the same event with probability 1−o(1/T), uniformly over the admitted dynamics? The comparator may use the true dynamics, time, state history and independent randomization. It satisfies the constraint almost surely and its cost is averaged over disturbances and its own randomization. The authors also ask about the weaker two-thirds power bound.

## What the evidence establishes

- **Schiffer & Janson · 29 Apr 2025** · [Theorems 1–2, pp. 13–14, p. 13](<https://arxiv.org/pdf/2410.21081v2#page=13>) — With additional assumptions on a specified parametric nonlinear comparator, the authors give two-thirds regret for sub-Gaussian noise and square-root regret for noise with sufficiently large support.
- **Schiffer & Janson · Jun 2026** · [Theorem 2 and Lemmas 2–3, p. 7](<https://raw.githubusercontent.com/mlresearch/v331/main/assets/schiffer26a/schiffer26a.pdf#page=7>) — In one dimension the authors prove square-root regret against the best truncated linear controller, treating small and large noise separately.
- **Hutchinson et al. · 7 May 2026** · [Theorem 1 and comparator on p. 4, p. 7](<https://arxiv.org/pdf/2604.22158v2#page=7>) — For vector systems with Gaussian disturbances, an optimistic covariance method achieves square-root regret. Its constraints bound each violation probability separately and its benchmark is a strongly stable linear controller.

Restricting the model-aware comparator to a prescribed parametric family narrows the claim.

## Source

Benjamin Schiffer, Lucas Janson · [Foundations of Safe Online Reinforcement Learning in the Linear Quadratic Regulator: Generalized Baselines](<https://arxiv.org/pdf/2410.21081v2#page=19>) · arXiv 2410.21081v2 · Section 5, final question, p. 19.

[Original formulation · 28 October 2024 preprint, p. 24](<https://arxiv.org/pdf/2410.21081v1#page=24>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-103) · [All questions](../../../README.md)
