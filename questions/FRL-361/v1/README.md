# Can an ensemble of random signs sustain structured exploration?

FRL-361 · Revision 1 · Conjecture · Posed 8 Feb 2026 · [FrontierRL](https://frontierrltheory.com/questions/frl-361.html)

Exploration › Persistent ensemble sampling · Stochastic linear bandits · Uniform exceedance frequency

A small, incrementally updated Gaussian ensemble can keep exploring in all directions despite data collected by its own predictions. Does the same property hold with just independent random signs as perturbations?

## Formulation

Consider a stochastic linear bandit with a known nonempty compact action set X in the Euclidean unit ball of ℝᵈ, unknown θ of norm at most one, and rewards yₜ=xₜ·θ+εₜ with centered 1-subgaussian noise conditional on the past and learner randomness used to choose xₜ. Write Vₜ=80I+Σ_{s≤t}xₛxₛᵀ and θ̂ₜ=Vₜ⁻¹Σ_{s≤t}xₛyₛ. Maintain m vectors S⁽ʲ⁾₀=√80 ζⱼ with independent equiprobable sign coordinates; update S⁽ʲ⁾ₜ=S⁽ʲ⁾ₜ₋₁+ξ⁽ʲ⁾ₜxₜ with fresh independent equiprobable signs sampled after the reward. All initial and incremental sign draws are independent of the preceding history. Each round selects a fresh uniform independent member j and maximizes x·(θ̂ₜ₋₁+γβₜ₋₁Vₜ₋₁⁻¹S⁽ʲ⁾ₜ₋₁) over X with a fixed measurable tie rule, where βₜ=√80+√(2 log(1/δ)+log(det Vₜ/80ᵈ)).

$$
\Pr\!\left[\min_{0\le t<T}\inf_{\|u\|_2=1}\frac1m\sum_{j=1}^m\mathbf1\{u^\top S_t^{(j)}\ge c\sqrt{u^\top V_tu}\}\ge p\right]\ge1-\delta
$$

Do universal constants c,p in (0,1) and a positive C exist such that this event holds for every d≥1, T≥max(2,d), δ in (0,1/2), m≥C d log(T/δ), action set, parameter and allowed noise law? Use γ=1/c and the same confidence parameter δ in Algorithm 1. Fixing the ridge parameter at 80 and using independent signs for both initialization and incremental perturbations specifies a concrete instance of the authors’ stated Rademacher conjecture.

## What the evidence establishes

- **Janz et al. · 29 Jun 2026** · [Corollary 5.6, p. 12](<https://raw.githubusercontent.com/mlresearch/v336/main/assets/janz26a/janz26a.pdf#page=12>) — For Gaussian initial and incremental perturbations the uniform exceedance event holds with c=1/40, p=1/10 and m≥2000d log(T/δ), for λ≥1.
- **Lee & Oh · 15 Jun 2025** · [Theorem 1 on p. 4, Remark 3 on pp. 5–6 and Appendix H, p. 4](<https://arxiv.org/pdf/2411.03932v3#page=4>) — For finite action sets of size K, a regret bound of order d³ᐟ²√T up to logarithms uses ensembles of order K log T. The analysis permits symmetric subgaussian perturbations, including random signs. Its ensemble requirement depends on the number of actions.
- **Janz et al. · Dec 2024** · [Theorem 1 and Remark 1, p. 4](<https://papers.nips.cc/paper_files/paper/2024/file/2a568a9a84577769d838793433c817d9-Paper-Conference.pdf#page=4>) — An earlier symmetrized sampler with continuous sphere initialization and uniform scalar perturbations attains regret of order d⁵ᐟ²√T up to logarithms with m of order d log T at polynomial confidence levels.
- **Hwang & Oh · 12 Sept 2026** · [Algorithm 1 and Theorem 1, p. 5](<https://arxiv.org/pdf/2609.13954v1#page=5>) — Restarting the Gaussian perturbations at changes of the design matrix reduces the needed ensemble to order d log d + d log log T at fixed confidence while preserving the leading regret bound.

Refreshing the entire ensemble periodically changes the persistent stochastic process in the conjecture.

## Source

David Janz, Arya Akhavan, Csaba Szepesvári · [Sharp analysis of linear ensemble sampling](<https://raw.githubusercontent.com/mlresearch/v336/main/assets/janz26a/janz26a.pdf#page=3>) · COLT 2026 · PMLR 336 · Introduction, conjecture about non-Gaussian perturbations, p. 3.

[Original formulation · February 2026 preprint, p. 3](<https://arxiv.org/pdf/2602.08026v1#page=3>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-361) · [All questions](../../../README.md)
