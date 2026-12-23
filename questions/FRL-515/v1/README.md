# Can generalized linear bandits pay a curvature-free corruption penalty?

FRL-515 · Revision 1 · Conjecture · Adapted from the formulation of 22 Jun 2026 · [FrontierRL](https://frontierrltheory.com/questions/frl-515.html)

Learning theory › Bandits · Heteroskedastic generalized linear rewards · Clean pseudo-regret

An algorithm can adapt to local reward variance while paying a corruption cost set by the smallest slope anywhere in the model. Can a different learner keep the local variance rate and remove that worst-case slope from the corruption coefficient?

## Formulation

At round t the learner sees a nonempty, possibly adaptive menu of unit-ball arms that attains its maximum clean mean and chooses xₜ. The adversary chooses dispersion τₜ after seeing xₜ, using any valid dispersion and the past. A clean scalar reward is drawn from the known canonical exponential family with natural parameter ⟨xₜ,θ⋆⟩ and conditional variance g(τₜ)μ′(⟨xₜ,θ⋆⟩), where g is the known positive dispersion multiplier. Here μ is the derivative of a strictly convex, three-times differentiable cumulant and θ⋆ has known Euclidean norm bound S. The derivative μ′ has a fixed upper bound on [−S,S], and |μ″(z)| is bounded by a fixed multiple of μ′(z) on ℝ. The adversary sees the clean reward before adding cₜ. The learner receives the perturbed reward and truthful τₜ, and knows a cap C on the sum of |cₜ|, enforced almost surely.

$$
R_T=\widetilde O\!\left(d\sqrt{\sum_{t=1}^Tg(\tau_t)\mu^\prime_{t,\star}}+d^2g_{\max}\kappa+d(C\vee 1)\right)
$$

Can some algorithm given T and a confidence level δ achieve this clean pseudo-regret against the best available arm each round with probability at least 1−δ? Each term pairs the dispersion actually chosen for the played arm with the slope μ′ₜ,⋆ evaluated at the best arm’s natural parameter. Here gₘₐₓ is the largest observed dispersion multiplier, and κ is the reciprocal of the minimum slope on [−S,S]. The bound may depend polynomially on S and on fixed regularity constants. The corruption coefficient may otherwise depend at most logarithmically on κ. The displayed comparison retains Theorem 2’s stochastic and transient terms and leaves running time unrestricted. The February conjecture fixed dispersions before play. The June version gave the same conjecture when dispersion can depend on the chosen action.

## What the evidence establishes

- **Kim et al. · 20 Oct 2026** · [Theorem 2, p. 6](<https://arxiv.org/pdf/2602.10971v3#page=6>) — The authors achieve the displayed stochastic and transient terms together with an additive corruption penalty proportional to d(1+κ)(C∨1), given a valid budget cap.
- **Yu et al. · Jul 2025** · [Theorem 4 and Corollary 5, p. 5](<https://raw.githubusercontent.com/mlresearch/v286/main/assets/yu25b/yu25b.pdf#page=5>) — The explicit corruption term in the generalized linear analysis contains K/k, the ratio of the upper and lower link-slope bounds. Its variance term uses the sequence of variance bounds for the observations.
- **Kim et al. · 20 Oct 2026** · [Theorem 4 and Appendix D (pp. 33–34), p. 8](<https://arxiv.org/pdf/2602.10971v3#page=8>) — A construction yields expected regret of order at least dC for sufficiently long horizons and applies to any learner in the stated setting.
- **Kim et al. · 20 Oct 2026** · [Appendix E, Proposition 1, p. 35](<https://arxiv.org/pdf/2602.10971v3#page=35>) — For the specified zero initialization and tuning, the authors’ own algorithm can incur expected regret of order κC on a two-arm logistic instance.

The target allows the transient to grow linearly in κ. The requested improvement concerns the term that increases with C.

## Source

Sanghwa Kim, Junghyun Lee, Se-Young Yun · [A Jointly Efficient and Near-Optimal Algorithm for Heteroskedastic Generalized Linear Bandits with Adversarial Corruptions](<https://arxiv.org/pdf/2602.10971v3#page=8>) · arXiv 2602.10971v3 · Section 5, discussion following Theorem 4, p. 8.

[Original formulation with adaptive dispersion · June 2026 preprint, p. 9](<https://arxiv.org/pdf/2602.10971v2#page=9>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-515) · [All questions](../../../README.md)
