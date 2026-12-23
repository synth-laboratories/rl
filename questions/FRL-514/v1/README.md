# Can contextual linear bandits pay only √d per unit of corruption?

FRL-514 · Revision 1 · Open question · Adapted from the formulation of 10 Oct 2024 · [FrontierRL](https://frontierrltheory.com/questions/frl-514.html)

Learning theory › Bandits · Adaptive linear contextual menus · Clean pseudo-regret

Weak reward corruption must be chosen before the learner draws its action. Can a linear bandit preserve the discount for this timing when the available actions themselves change adaptively?

## Formulation

Fix an unknown θ in ℝᵈ with Euclidean norm at most √d. Based on past observations, an adversary presents a nonempty finite menu Aₜ of unit-ball arms and fixes a hidden perturbation εₜ(a) in [−1,1] for every available arm. Each clean linear mean ⟨a,θ⟩ is in [−1,1]. The learner then draws aₜ and observes only ⟨aₜ,θ⟩+εₜ(aₜ)+ξₜ, with noise bounded by one and centered conditional on the history, current menu, perturbations and chosen arm. The learner knows an upper bound C∞ on the sum over t of maxₐ∈Aₜ |εₜ(a)|, enforced almost surely.

$$
R_T=\sum_{t=1}^T(\max_{a\in A_t}\langle a,\theta\rangle-\langle a_t,\theta\rangle)=\widetilde O(d\sqrt T+\sqrt d\,C_\infty)
$$

Does an algorithm given the horizon, confidence level δ and budget cap achieve this clean pseudo-regret with probability at least 1−δ, uniformly over all admissible environments? The rate tests the smaller dimension dependence discussed by the authors. This formulation fixes finite menus, bounded conditional noise and a supplied cap. Logarithmic factors in T, d, 1/δ and the largest menu size are allowed.

## What the evidence establishes

- **He et al. · 10 Jul 2022** · [Theorem 4.2 and Remark 4.4 (pp. 9–10), p. 9](<https://arxiv.org/pdf/2205.06811v2#page=9>) — Weighted OFUL gives a high-probability guarantee for changing menus. Its weak-corruption specialization multiplies the budget by d.
- **Liu et al. · Dec 2024** · [Theorem 4.1, p. 5](<https://proceedings.neurips.cc/paper_files/paper/2024/file/2b2e142192092fd72a9ad2f4e10aa482-Paper-Conference.pdf#page=5>) — The smaller √d coefficient is achieved for a single fixed action set with stochastic linear rewards and before-action corruption.
- **Buyukkalayci et al. · 5 Sept 2026** · [Corollary F.2 (pp. 26–27), p. 26](<https://arxiv.org/pdf/2603.12530v3#page=26>) — With exogenous mixing Markov contexts and an unknown before-action budget, the bound is additive with a d to the three-halves coefficient. The argument uses a stationary context law and its mixing rate.

The adversary commits to an entire perturbation function before the action is drawn. The comparator may switch arms with the menu and uses the same clean parameter throughout.

## Source

Haolin Liu, Artin Tajdini, Andrew Wagenmaker, Chen-Yu Wei · [Corruption-Robust Linear Bandits: Minimax Optimality and Gap-Dependent Misspecification](<https://proceedings.neurips.cc/paper_files/paper/2024/file/2b2e142192092fd72a9ad2f4e10aa482-Paper-Conference.pdf#page=10>) · NeurIPS 2024 proceedings · Section 7, second open question, p. 10.

[Original formulation · October 2024 preprint, p. 12](<https://arxiv.org/pdf/2410.07533v1#page=12>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-514) · [All questions](../../../README.md)
