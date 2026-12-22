# Can costly bandit exploration adapt to the individual reward gaps?

FRL-355 · Revision 1 · Open question · Posed 7 Jun 2022 · [FrontierRL](https://frontierrltheory.com/questions/frl-355.html)

Exploration › Costly exploration · Stochastic-constrained and adversarial bandits · Regret with action switches

Changing actions costs a bandit learner an extra unit of regret. Can the learner charge this exploration cost to each arm’s own gap while retaining a worst-case guarantee?

## Formulation

There are K arms, with 3 ≤ K and K smaller than the known horizon T. At each round t, the learner chooses I_t and observes only ℓ_t(I_t), for a loss vector ℓ_t in [0,1]^K. Each change of arm after the first round costs one. Let S_T count switches and C_T=E[Σ_t ℓ_t(I_t)+S_T]−min_i Σ_t E[ℓ_t(i)]. One regime fixes an arbitrary deterministic loss table before play. In the constrained regime the full random loss table is generated before play independently of the learner’s randomness. A fixed arm i* has positive conditional expected gaps Δ_i=E[ℓ_t(i)−ℓ_t(i*) | ℓ_1,…,ℓ_{t−1}] for all other arms i, constant in t and history. The learner knows neither the regime nor the gaps.

$$
C_T^{\rm adv}=\widetilde O(K^{1/3}T^{2/3}),\quad C_T^{\rm sc}=O\!\left(\min\left\{K^{1/3}T^{2/3},\log T\sum_{i\ne i^*}\Delta_i^{-2}\right\}\right)
$$

Can one algorithm satisfy both expected cost-regret bounds uniformly over K, T and the eligible loss laws? The authors propose replacing the shared minimum-gap factor by a sum of individual inverse squared gaps. Our restricted stochastically constrained model fixes a free initial choice and unit switching cost and uses the history-conditional gap condition for loss tables generated before play. Hidden factors in the adversarial rate are logarithmic in K and T.

## What the evidence establishes

- **Rouyer et al. · Jul 2021** · [Theorem 1, p. 3](<https://proceedings.mlr.press/v139/rouyer21a/rouyer21a.pdf#page=3>) — Tsallis-Switch reduces switches using growing blocks and attains the adversarial rate, but its stochastic-constrained guarantee contains a polynomial term in the horizon.
- **Amir et al. · Dec 2022** · [Theorem 1, equations (4)–(5), p. 3](<https://proceedings.neurips.cc/paper_files/paper/2022/file/6590cb829f5ffef50050f3e5845fbb4c-Paper-Conference.pdf#page=3>) — The authors improve the simultaneous constrained-regret guarantee. The switching-cost term multiplies the inverse of the smallest gap by the sum of the inverse gaps.
- **Amir et al. · Dec 2022** · [Theorem 2 and proof on pp. 7–8, p. 4](<https://proceedings.neurips.cc/paper_files/paper/2022/file/6590cb829f5ffef50050f3e5845fbb4c-Paper-Conference.pdf#page=4>) — Under a constant-order adversarial regret guarantee and unit switching cost, their lower bound matches the two-arm gap exponent up to logs. It leaves the dependence on a vector of heterogeneous gaps unresolved.
- **Gan · 22 Nov 2026** · [Theorem 1, p. 2](<https://arxiv.org/pdf/2611.29438v1#page=2>) — A November 2026 preprint claims a sharp worst-case minimax rate with an improved logarithmic factor for unit switching cost. Its guarantees concern arbitrary fixed loss tables.

The paper also allows losses reacting to past actions. This formulation fixes the complete loss table before play, while still allowing temporal dependence in the constrained regime.

## Source

Idan Amir, Guy Azov, Tomer Koren, Roi Livni · [Better Best of Both Worlds Bounds for Bandits with Switching Costs](<https://proceedings.neurips.cc/paper_files/paper/2022/file/6590cb829f5ffef50050f3e5845fbb4c-Paper-Conference.pdf#page=9>) · NeurIPS 2022 · Section 6, Open Question 1 (specific proposed term replacement); Theorem 1 on p. 3, p. 9.

[Original formulation · June 2022 preprint, p. 12](<https://arxiv.org/pdf/2206.03098v1#page=12>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-355) · [All questions](../../../README.md)
