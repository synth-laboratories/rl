# Can Tsallis-INF tolerate a fixed fraction of corrupted losses?

FRL-345 · Revision 1 · Open question · Posed 13 Sept 2019 · [FrontierRL](https://frontierrltheory.com/questions/frl-345.html)

Exploration › Corrupted bandits · Moderate contamination · Pseudo-regret

An adversary can replace calendar-time losses in an otherwise stochastic bandit. Can the Tsallis-INF update still learn at a logarithmic-type rate when the number of replacements can grow linearly?

## Formulation

Take K≥2 arms with independently generated losses in [0,1], identically distributed over time for each arm, with fixed means μᵢ and a unique best mean arm i_*. For i≠i_* let Δᵢ be μᵢ minus the best mean, and let Δ_min be the smallest such gap. Before play the adversary chooses round-arm locations and replacement losses in [0,1]. For each prefix t at or after an unknown integer τ≥1, at most tΔᵢ/4 locations of each i≠i_* and tΔ_min/4 of i_* are replaced. All remaining losses follow their original independent stochastic laws. From zero cumulative loss estimates, at round t choose pₜ minimizing the probability-weighted estimated cumulative loss up to t−1 minus (4/ηₜ)∑ᵢ√pᵢ on the simplex, with ηₜ=2/√t. Draw Iₜ from pₜ and observe only ℓₜ,Iₜ. Increase its estimate by ℓₜ,Iₜ/pₜ,Iₜ and leave other estimates unchanged. The update does not use τ, the gaps, the contamination schedule or the horizon. Set R̄_T=E[∑ₜℓₜ,Iₜ]−min_i E[∑ₜℓₜ,i].

$$
\overline R_T=O_{K,\tau,\Delta}(\log^3(eT))
$$

For every fixed K, τ and positive suboptimality gaps, is this pseudo-regret bound uniform over the stochastic laws, contamination schedules and horizons T≥τ? The authors ask for logarithmic-type regret in this model. The displayed cubic-logarithm benchmark is taken from the earlier EXP3++ theorem, using the importance-weighted Tsallis-INF variant of Theorem 1.

## What the evidence establishes

- **Seldin & Slivkins · Jun 2014** · [Theorem 5, p. 4](<https://proceedings.mlr.press/v32/seldinb14.pdf#page=4>) — EXP3++ with arm-specific exploration has a cubic-logarithm expected regret guarantee in the moderately contaminated model.
- **Zimmert & Seldin · 2 Mar 2022** · [Section 5.2, p. 16](<https://arxiv.org/pdf/1807.07623v6#page=16>) — The September 2019 revision withdraws the earlier conference analysis of both intermediate regimes. The journal paper and final preprint retain the question for the moderately contaminated stochastic regime and the adversarial regime with a cumulative gap.
- **Masoudian & Seldin · Aug 2021** · [Theorem 3 (continues on p. 7), p. 6](<https://proceedings.mlr.press/v134/masoudian21a/masoudian21a.pdf#page=6>) — A reduced-variance Tsallis-INF variant has improved regret bounds in terms of aggregate corruption magnitude. The rate can still grow polynomially in T when the corruption magnitude grows linearly.

Here contamination limits apply to individual arms on every sufficiently long prefix. A single total corruption budget or a deterministic gap in the realized loss table describes a different model.

## Source

Julian Zimmert, Yevgeny Seldin · [Tsallis-INF: An Optimal Algorithm for Stochastic and Adversarial Bandits](<https://arxiv.org/pdf/1807.07623v6#page=16>) · arXiv 1807.07623v6 · Section 5.2, Open Problem: The Performance in Seldin and Slivkins’ Environments, p. 16.

[Original open formulation · September 2019 preprint, p. 12](<https://arxiv.org/pdf/1807.07623v3#page=12>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-345) · [All questions](../../../README.md)
