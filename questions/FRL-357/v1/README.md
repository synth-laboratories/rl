# Can single-seed Thompson sampling remove its remaining subset-size penalty?

FRL-357 · Revision 1 · Open question · Posed 29 Jun 2026 · [FrontierRL](https://frontierrltheory.com/questions/frl-357.html)

Exploration › Combinatorial posterior sampling · Gaussian semi-bandits · Expected regret

A semi-bandit learner can use the same Gaussian draw to explore all base items. Its current regret analysis pays an extra factor determined by the size of an optimal combination. Can the factor be removed while preserving the marginal sampling distributions?

## Formulation

There are m≥1 base arms and a known finite family I of feasible subsets covering all arms, with k=max_{S∈I}|S|≥1. In each round, conditional on the past, Zᵢ∼N(μᵢ,1) has fixed unknown mean and is independent of the fresh learner seed. Coordinates may be dependent within a round. Playing S reveals Zᵢ for i∈S. The known reward r(S,u) depends only on selected coordinates, is coordinatewise nondecreasing and satisfies |r(S,u)−r(S,v)|≤BΣ_{i∈S}|uᵢ−vᵢ| for all u,v and a positive constant B. Run CTS³, initializing with a fixed sequence of at most m feasible subsets covering all arms. Subsequently draw one fresh X∼N(0,1) per round, set θᵢ=μ̂ᵢ+X/√Nᵢ using the empirical mean and observation count, and choose Sₜ maximizing r(S,θ) with an exact oracle and fixed tie order. Set Δ(S)=max_U r(U,μ)−r(S,μ), Δ_max=max_S Δ(S) and R_T=ΣₜΔ(Sₜ).

$$
\mathbb E[R_T]\le 2m\Delta_{\max}+\widetilde O(B\sqrt{mkT})
$$

Does this fixed algorithm obey the displayed expected-regret bound for every admissible model and integer horizon T after the initialization, with universal constants and polylogarithmic factors only in T, m and 1+Δ_max? The order for resolving ties and a fixed covering sequence are explicit conventions. The source asks for removal of √k*, where k* is the cardinality of an optimal subset. The classical comparison lower bound is stated for bounded additive semi-bandits.

## What the evidence establishes

- **Jin et al. · 29 Jun 2026** · [Theorem 4.1, (4.4)–(4.5), p. 12](<https://raw.githubusercontent.com/mlresearch/v336/main/assets/jin26a/jin26a.pdf#page=12>) — The uninflated shared-marginal algorithm achieves expected worst-case regret of order B√(mkk*T) up to polylogarithmic factors, plus the displayed initialization term.
- **Kveton et al. · 21 Feb 2015** · [Proposition 2, p. 7](<https://proceedings.mlr.press/v38/kveton15.pdf#page=7>) — For bounded additive stochastic semi-bandits, the K-path lower bound has order min(√(mkT),kT) when m/k is an integer. It provides the comparison scale in the long-horizon regime and uses Bernoulli rewards.
- **Huang et al. · 12 May 2026** · [Algorithm 2 and Theorem IV.2, p. 5](<https://arxiv.org/pdf/2605.09277v2#page=5>) — CL-SG draws one shared Gaussian seed, inflates the variance on each coordinate logarithmically in time and attains order √(mkT) up to logarithms for bounded base rewards and additive sleeping semi-bandits.

The Gaussian coordinate marginals, shared draw, exact optimization oracle and general monotone smooth reward class specify the target. Guarantees for independently sampled, inflated-variance or additive-only variants concern different algorithms or model classes.

## Source

Tianyuan Jin, Heyang Zhao, Vincent Y. F. Tan, Quanquan Gu · [Avoiding exp(k*) Scaling for Thompson Sampling in Combinatorial Semi-Bandits: From Multiple Seeds to a Single Seed](<https://raw.githubusercontent.com/mlresearch/v336/main/assets/jin26a/jin26a.pdf#page=13>) · COLT 2026 · PMLR 336 · Remark 4.2 and Section 5, Closing the √k* gap, p. 13.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-357) · [All questions](../../../README.md)
