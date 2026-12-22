# Can immediate multitask Thompson sampling updates retain the regret rate?

FRL-471 · Revision 1 · Conjecture · Posed 17 Jun 2022 · [FrontierRL](https://frontierrltheory.com/questions/frl-471.html)

Exploration › Robust bandit transfer · Concurrent stochastic bandits · Expected collective regret

Shared observations can save exploration across related bandit tasks. Does the gain persist when every player refreshes every arm’s index distribution after each round?

## Formulation

There are M players with K arms each. Rewards are independent draws from fixed player-arm laws on [0,1]. For each arm i, player means μᵖᵢ differ pairwise by at most known ε in (0,1]. On an oblivious schedule Pₜ, active players act simultaneously, then share actions and outcomes. The horizon T is known. Write nᵖᵢ,nᵢ for individual and pooled counts, and mᵖᵢ,mᵢ for empirical means (zero when empty). Initially both index distributions have mean 0 and variance c₂. After each round refresh every player and arm. For the next round, use the individual normal with mean mᵖᵢ, variance c₂/max(nᵖᵢ,1) when nᵖᵢ≥c₁ ln(T)/ε²+2M. Otherwise use the pooled normal with mean mᵢ+ε, variance c₂/max(nᵢ−M,1). Each active player draws independent indices from these distributions, conditional on the past, and pulls the largest.

$$
\operatorname{Reg}(T)\le\widetilde O\!\left(\sqrt{|I|P}+\sqrt{M(K-|I|-1)P}+M^2K\right)
$$

Do there exist universal positive constants c₁,c₂ and fixed constants hidden in the rate, including the powers of logarithms, such that the displayed bound holds for every player and arm count, positive ε, instance and oblivious schedule whenever T exceeds K and M? Reg is the expected sum, over active player-rounds, of the player’s best mean minus the selected arm’s mean. P=Σₜ|Pₜ| and I consists of arms with a gap above 10ε for some player. We use the gap-independent rate of Theorem 4.2 as the editorial benchmark for the authors’ conjecture about ROBUSTAGG-TS-V. The authors also conjecture comparable gap-dependent regret. Restricting ε to positive values gives a well-defined threshold.

## What the evidence establishes

- **Wang et al. · Jul 2022** · [Theorems 4.1 and 4.2, p. 5](<https://proceedings.mlr.press/v162/wang22an/wang22an.pdf#page=5>) — With selective, delayed index refreshes, the authors establish the displayed rate and a logarithmic gap-dependent bound.
- **Wang et al. · Apr 2021** · [Theorems 5 and 8, pp. 4–5, p. 5](<https://proceedings.mlr.press/v130/wang21e/wang21e.pdf#page=5>) — Confidence-bound algorithms exploit task similarities and achieve nearly optimal collective regret when every player acts in every round.
- **Wang et al. · Jul 2022** · [Theorem D.2, p. 49](<https://proceedings.mlr.press/v162/wang22an/wang22an.pdf#page=49>) — In the general activation model, a modified UCB algorithm achieves a comparable rate with the 5ε subpar-arm cutoff and additive MK term.
- **Wang et al. · Jul 2022** · [Appendix E.1, p. 50, Figure 6 on p. 54, p. 50](<https://proceedings.mlr.press/v162/wang22an/wang22an.pdf#page=50>) — Immediate refreshes give comparable empirical regret in synthetic experiments. The delayed-update analysis uses Gaussian distribution parameters that remain fixed between local arm pulls, a property full refreshes need not preserve.

Replacing the specified Gaussian sampling rule with a UCB rule, imposing a Bayesian task prior, or restricting the schedule to simultaneous participation creates a different question.

## Source

Zhi Wang, Chicheng Zhang, Kamalika Chaudhuri · [Thompson Sampling for Robust Transfer in Multi-Task Bandits](<https://proceedings.mlr.press/v162/wang22an/wang22an.pdf#page=4>) · ICML 2022 · Section 3, Algorithm 1 discussion and Appendix E.1, p. 4.

[Original formulation · June 2022 preprint, p. 4](<https://arxiv.org/pdf/2206.08556v1#page=4>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-471) · [All questions](../../../README.md)
