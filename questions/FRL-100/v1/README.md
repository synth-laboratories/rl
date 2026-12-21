# How small can swap regret be with one loss observation per round?

FRL-100 · Revision 1 · Open question · Posed 29 Jun 2026 · [FrontierRL](https://frontierrltheory.com/questions/frl-100.html)

Learning theory › Bandit swap regret · Convex losses on an interval · Expected realized swap regret

A learner chooses a point on an interval and sees the loss at that point. How much better could it have done by consistently substituting a different action for every point it actually played?

## Formulation

On round t, a learner chooses a distribution ρₜ on [0,1]. After seeing ρₜ and the history, an adversary chooses a convex 1-Lipschitz loss ℓₜ from [0,1] to [−1,1]. The learner then draws pₜ from ρₜ and observes the scalar ℓₜ(pₜ). After T rounds, compare the realized loss with the best map σ from [0,1] to itself chosen in hindsight. The same σ applies at every occurrence of a repeated pₜ. Take the infimum over randomized learning strategies, which may know T, and the supremum over adversaries with this timing.

$$
\inf_{\mathrm{alg}}\sup_{\mathrm{adv}}\mathbb E\left[\sup_{\sigma:[0,1]\to[0,1]}\sum_{t=1}^T\{\ell_t(p_t)-\ell_t(\sigma(p_t))\}\right]
$$

What is the optimal dependence on T, up to logarithmic factors? In particular, does one scalar observation per round preserve the square-root rate that holds when the learner can query the whole loss function?

## What the evidence establishes

- **Hu et al. · 29 Jun 2026** · [Theorem 2, p. 3](<https://raw.githubusercontent.com/mlresearch/v336/main/assets/hu26a/hu26a.pdf#page=3>) — With full access to each round’s loss function after choosing the distribution, a polynomial-time strategy gives O(√T log T) expected swap regret against adaptive adversaries.
- **Hu et al. · 29 Jun 2026** · [Lemma 4, p. 4](<https://raw.githubusercontent.com/mlresearch/v336/main/assets/hu26a/hu26a.pdf#page=4>) — Independent random absolute losses already force Ω(√T) expected swap regret, even with full feedback.
- **Huang & Pan · 2 Jul 2023** · [Corollary 5.4, p. 7](<https://proceedings.mlr.press/v216/huang23b/huang23b.pdf#page=7>) — With K discrete actions and bandit feedback, the expected realized swap regret is O(K√(T log K)). Hu et al. point to finite grids for a sublinear guarantee on the interval.
- **Bubeck et al. · Jul 2015** · [Theorem 1, p. 2](<https://proceedings.mlr.press/v40/Bubeck15a.pdf#page=2>) — For one-dimensional bandit convex optimization against an oblivious loss sequence, O(√T log T) regret is possible against the best single fixed action.

The hindsight maximum is taken over all fixed substitutions of the played point, including nonlinear maps. External regret only allows constant maps.

## Source

Lunjia Hu, Jon Schneider, Yifan Wu · [Near-optimal Swap Regret Minimization for Convex Losses](<https://raw.githubusercontent.com/mlresearch/v336/main/assets/hu26a/hu26a.pdf#page=3>) · COLT 2026 · PMLR 336 · Section 1.1, Feedback model, p. 3.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-100) · [All questions](../../../README.md)
