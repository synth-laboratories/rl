# Does uniform top-two sampling attain at least half the optimal best-set rate?

FRL-349 · Revision 1 · Conjecture · Posed 7 Dec 2016 · [FrontierRL](https://frontierrltheory.com/questions/frl-349.html)

Exploration › Pure exploration · Finite stochastic bandits · Posterior error exponent

A simple exploration rule samples an arm on which two posterior guesses of the best set disagree. Does its posterior learn an entire best set almost as quickly as the best possible allocation?

## Formulation

Each pull of one of K arms yields a sample from a shared canonical one-parameter exponential family, independent across times. Its sufficient statistic is strictly increasing and its log-partition function is twice differentiable with bounded first derivative on [a,b]. The joint prior density on (a,b)ᴷ is bounded above and away from zero. Fix θ* in that cube with a unique top-m set S*, m from 2 to K−1. From posterior Πₙ draw the top-m set S of a parameter sample. Keep drawing independently until a different set S′ appears. Pull an arm uniformly from their symmetric difference. Define Γ* as the maximum over probability vectors w of the infimum of Σᵢ wᵢ KL(Pθ*ᵢ || Pλᵢ) over λ in (a,b)ᴷ with λⱼ strictly larger than λᵢ for some i∈S*, j∉S*.

$$
\liminf_{n\to\infty}-\frac1n\log\Pi_n\{\theta:S_m(\theta)\ne S^*\}\ \ge\ \frac{\Gamma^*}{2}\quad\text{a.s.}
$$

Sₘ(θ) denotes the m largest parameters of θ, with ties broken by arm index. For each fixed admissible true parameter and prior, the probability-one statement concerns observations and algorithm randomness. The liminf formulation of Russo’s factor-two conjecture and the tie convention are editorial. Γ* is the best attainable exponential rate of decay of posterior incorrect-set mass.

## What the evidence establishes

- **Russo · 16 Apr 2020** · [Theorem 1, especially its factor-two guarantee, p. 13](<https://djrusso.github.io/docs/best_arm_identification_body.pdf#page=13>) — For one best arm the fair-coin top-two rule already obtains at least half the optimal posterior exponent under the bounded exponential-family and prior assumptions.
- **Shi et al. · 30 Jun 2023** · [Theorem 4, contextual top-m selection, p. 20](<https://arxiv.org/pdf/2306.17704v1#page=20>) — A contextual extension of top-two sampling asymptotically satisfies a necessary pairwise information-balance condition; the paper's posterior optimality theorem covers one selected design per context, leaving the factor-two claim for the original uniform rule unproved.
- **Goldberger & Rudi · 20 Oct 2026** · [Theorem 2 and following paragraph, p. 16](<https://arxiv.org/pdf/2610.26407v2#page=16>) — A distinct threshold-based rule attains at least half the optimal posterior error exponent for general top-set size under the paper’s independent bounded priors, regularity, bounded-batch and threshold-uniqueness assumptions. Its theorem also explicitly covers posterior error probability.

A threshold-based allocation, adaptive weighting of contested arms, or a frequentist fixed-budget error exponent would change the question.

## Source

Daniel Russo · [Simple Bayesian Algorithms for Best-Arm Identification](<https://djrusso.github.io/docs/best_arm_identification_body.pdf#page=22>) · Operations Research 68(6), 2020 · Section 8.3, Top m-Arm Identification (printed p. 1645), p. 22.

[Original formulation · December 2016 preprint, p. 22](<https://arxiv.org/pdf/1602.08448v3#page=22>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-349) · [All questions](../../../README.md)
