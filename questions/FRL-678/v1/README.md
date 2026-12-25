# What are the tight minimax regret and inventory-constrained competitive ratios for dynamic assortment optimization beyond MNL?

FRL-678 · Revision 1 · Open question · Adapted from the formulation of 27 Jun 2018 · [FrontierRL](https://frontierrltheory.com/questions/frl-678.html)

Exploration › Revenue management bandits · Nested logit and Markov choice · Minimax regret and competitive ratio

Multinomial logit dynamic assortment achieves tight √(NT) bandit regret and unified inventory-constrained competitive ratios. Moving one step beyond IIA to Nested Logit and Markov-Chain choice models leaves both the tight minimax regret scaling in nests and parameters and optimal inventory-constrained competitive ratios open.

## Formulation

A retailer manages N products with revenues r_1, …, r_N in [0, 1] (and optional initial inventory capacities c_1, …, c_N in N). Over T sequential arrivals, the seller offers an assortment S_t ⊆ [N] and observes a single choice i_t in S_t ∪ {0} drawn from either an M-nest Nested Logit model with unknown item utilities v_{m,i}, dissimilarity parameters γ_m in (0, 1], and (possibly unknown) nest partition, or a Markov-Chain choice model with unknown arrival distribution λ and substitution transition matrix ρ. Regret R_T compares expected revenue against the optimal static assortment (or optimal dynamic inventory-constrained policy).

$$
R_T^{\mathrm{NL}} = \widetilde{\Theta}\!\left(\sqrt{N T}\right)\ \text{vs.}\ \widetilde{O}\!\left(\sqrt{M N T}\right),\qquad \mathrm{ALG}_{\mathrm{inv}}(\mathcal{I})\ge \Gamma^*\,\mathrm{OPT}_{\mathrm{inv}}(\mathcal{I}).
$$

First, establish matching minimax regret lower and upper bounds for dynamic assortment selection under M-nest Nested Logit (determining whether the extra √M factor in Õ(√(MNT)) is removable and extending to unknown dissimilarity parameters and unknown nests) and under unknown Markov-Chain choice models from single-choice feedback alone. Second, determine the optimal constant competitive ratios for inventory-constrained dynamic assortment under Nested Logit and Markov-Chain choice.

## What the evidence establishes

- **Agrawal et al. · 13 Jun 2017** · [Theorem 1, p. 10, p. 10](<https://arxiv.org/pdf/1706.03880v1#page=10>) — Establishes the tight Õ(√(NT)) minimax regret benchmark for dynamic assortment selection under the Multinomial Logit choice model.
- **Chen et al. · 27 Jun 2018** · [Theorem 1, p. 11, and Section 7, Conclusions, p. 21, p. 21](<https://arxiv.org/pdf/1806.10410v1#page=21>) — Proves UCB regret bounds for dynamic assortment under Nested Logit models and poses establishing a matching minimax lower bound and closing the nest-count dependence as open.
- **Sun et al. · 4 Apr 2024** · [Section 1, pp. 2–3, and Endnotes, p. 29, p. 3](<https://arxiv.org/pdf/2404.03604v1#page=3>) — Develops a unified algorithmic framework for inventory- and budget-constrained dynamic assortment under MNL choice while highlighting general choice models and stochastic horizons as open.

Plain Multinomial Logit models (M = 1, γ_1 = 1) and settings where the seller observes full latent substitution paths rather than only the final chosen item do not settle the non-IIA Nested Logit and Markov-Chain choice frontiers.

## Source

Xi Chen, Yining Wang, Yuan Zhou · [Dynamic Assortment Selection under the Nested Logit Models](<https://arxiv.org/pdf/1806.10410v1#page=21>) · arXiv 1806.10410v1 · Section 1, p. 2, Section 4, p. 14, and Section 7, Conclusions, p. 21.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-678) · [All questions](../../../README.md)
