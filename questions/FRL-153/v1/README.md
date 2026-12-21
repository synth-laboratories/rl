# How many Gaussian perturbations let an ensemble match linear UCB?

FRL-153 · Revision 1 · Open question · Posed 26 Jun 2026 · [FrontierRL](https://frontierrltheory.com/questions/frl-153.html)

Exploration › Randomized exploration · Stochastic linear bandit · High-probability regret

A linear bandit can replace a confidence bonus by the largest of several random projections. How many projections per round preserve the advantage of a full confidence bonus?

## Formulation

Choose actions x from a fixed nonempty compact subset of the unit ball in d dimensions. Pulling x pays xᵀθ plus centered 1-sub-Gaussian noise conditional on the past and chosen action, with unknown θ of norm at most one. Before round t, let Vₜ be the identity plus the sum of earlier action outer products and θ̂ₜ the ridge estimate. Set βₜ=1+√(d log((1+t)/δ)). Ensemble Absolute Thompson Sampling draws N independent standard Gaussian vectors gᵢ afresh each round and maximizes xᵀθ̂ₜ+βₜ maxᵢ |xᵀVₜ⁻¹ᐟ²gᵢ|/√(2 log N). Fix a measurable tie rule. Choose the integer N≥2 before play using only d, the horizon T and confidence δ.

$$
\Pr\!\bigl(R_T(\mathrm{EATS}_N)\le C d\sqrt T\log(T/\delta)\bigr)\ge 1-\delta
$$

For all positive integers d,T and δ in (0,1/2), how small can N be while guaranteeing this bound with one universal constant C across all admitted arm sets and environments? R_T sums gaps in mean reward from the best fixed action. The unit norm and noise bounds, unit ridge parameter and fixed tie rule specify a normalized version of the authors’ question.

## What the evidence establishes

- **Kitamura et al. · Aug 2026** · [Proposition 5.4 and Theorem 4.4 on p. 6, p. 9](<https://rlj.cs.umass.edu/2026/papers/Paper44.pdf#page=9>) — The optimized ensemble score converges in probability to the optimized UCB score as the ensemble grows. The separately calibrated single-perturbation rule has leading dimension dependence d to the three-halves power.
- **Abbasi-Yadkori et al. · Dec 2011** · [Theorem 3, p. 5](<https://proceedings.neurips.cc/paper_files/paper/2011/file/e1d5be1c7f2f456670de3d53c7b54f4a-Paper.pdf#page=5>) — Optimizing over an ellipsoidal confidence region gives regret linear in dimension and square-root in horizon, up to a logarithm.
- **Janz et al. · 29 Jun 2026** · [Theorem 4.1 and discussion on p. 8, p. 7](<https://raw.githubusercontent.com/mlresearch/v336/main/assets/janz26a/janz26a.pdf#page=7>) — A persistent ensemble attains the d-to-the-three-halves regret rate using a randomly drawn model. The paper also discusses maximizing over the same persistent models.
- **Hwang & Oh · 12 Sept 2026** · [Theorem 1 and Theorem 2 on p. 9, p. 5](<https://arxiv.org/pdf/2609.13954v1#page=5>) — Refreshing models by epochs reduces the ensemble size while retaining the d-to-the-three-halves regret rate on arbitrary compact arm sets. Its sharper finite-set rate depends on the number of arms.

Using an ensemble of persistent models or changing the maximum-of-absolute-projections score changes the algorithm being evaluated.

## Source

Toshinori Kitamura, Shuai Liu, Csaba Szepesvári · [Randomized Exploration for Linear Bandits via Absolute Perturbations](<https://rlj.cs.umass.edu/2026/papers/Paper44.pdf#page=9>) · Reinforcement Learning Journal 7, 2026 · Remark 5.3, after Proposition 5.4, and Algorithm 2, p. 9.

[Original formulation · June 2026 preprint, p. 8](<https://arxiv.org/pdf/2606.28616v1#page=8>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-153) · [All questions](../../../README.md)
