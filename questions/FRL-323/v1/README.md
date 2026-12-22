# Can Tsallis-INF exploit a persistent gap in cumulative losses?

FRL-323 · Revision 1 · Open question · Posed 13 Sept 2019 · [FrontierRL](https://frontierrltheory.com/questions/frl-323.html)

Exploration › Bandit adaptation · Oblivious adversary · Expected regret

One bandit algorithm learns quickly when there is a best arm in expectation. Can the same algorithm learn quickly when the advantage exists only in cumulative losses over time?

## Formulation

An oblivious adversary fixes T vectors ℓₜ∈[0,1]^K for K≥2 arms. There is a fixed arm i_* and an unknown integer τ≥1 and unknown positive gaps Δᵢ such that ∑ₛ₌₁ᵗ(ℓₛ,i−ℓₛ,i_*) ≥ tΔᵢ for every prefix τ≤t≤T and each i≠i_*. Run symmetric half-order Tsallis-INF from zero cumulative loss estimates. At round t, pₜ minimizes the probability-weighted estimated cumulative loss up to t−1 minus (4/ηₜ)∑ᵢ√pᵢ over the probability simplex, with ηₜ=2/√t. Draw Iₜ from pₜ, observe ℓₜ,Iₜ and increase the estimate of Iₜ by ℓₜ,Iₜ/pₜ,Iₜ. Other estimates stay fixed. Measure regret R_T=∑ₜ(ℓₜ,Iₜ−ℓₜ,i_*).

$$
\mathbb E R_T=O_{K,\tau,\Delta}(\log^3(eT))
$$

For every fixed K, τ and positive gap vector, does the expected regret obey this rate uniformly over horizons T≥τ and eligible tables? The authors ask whether Tsallis-INF can attain logarithmic-type regret. The cubic-logarithm benchmark is specified here from the earlier EXP3++ theorem, using the importance-weighted Tsallis-INF variant of Theorem 1.

## What the evidence establishes

- **Seldin & Slivkins · Jun 2014** · [Theorem 6, p. 4](<https://proceedings.mlr.press/v32/seldinb14.pdf#page=4>) — The EXP3++ algorithm with extra arm-specific exploration has a cubic-logarithm expected regret guarantee when prefix gaps persist.
- **Zimmert & Seldin · 2 Mar 2022** · [Theorem 1 (continues on p. 10), p. 9](<https://arxiv.org/pdf/1807.07623v6#page=9>) — Tsallis-INF with the displayed learning rate has square-root worst-case expected regret and logarithmic regret when its regret lower bounds the expected gap-weighted pull count, up to a fixed slack. Section 5.2 explicitly corrects the earlier 2019 analysis of cumulative-gap environments.
- **Pogodin & Lattimore · Jul 2020** · [Theorem 6.3, p. 9](<https://proceedings.mlr.press/v115/pogodin20a/pogodin20a.pdf#page=9>) — A different INF algorithm with forced exploration attains an asymptotic squared-logarithm times log-logarithm expected regret rate under linear separation along infinite loss sequences.

A positive conditional expected loss gap in each individual round is covered by the stochastic self-bounding analysis.

## Source

Julian Zimmert, Yevgeny Seldin · [Tsallis-INF: An Optimal Algorithm for Stochastic and Adversarial Bandits](<https://arxiv.org/pdf/1807.07623v6#page=16>) · arXiv 1807.07623v6 · Section 5.2, Open Problem: The Performance in Seldin and Slivkins’ Environments, p. 16.

[Original open formulation · September 2019 preprint, p. 12](<https://arxiv.org/pdf/1807.07623v3#page=12>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-323) · [All questions](../../../README.md)
