# Can a tabular learner track a changing policy at the optimal state-count rate?

FRL-386 · Revision 1 · Open question · Posed Feb 2024 · [FrontierRL](https://frontierrltheory.com/questions/frl-386.html)

Learning theory › Dynamic regret · Adversarial tabular MDPs · Occupancy path length

A learner can observe its trajectory and see the full loss table after each episode, even though it has to estimate the dynamics. Can its regret keep the optimal state dependence while tracking an arbitrary sequence of comparator policies?

## Formulation

Consider K episodes of a loop-free tabular MDP with H transitions per episode, S states in H+1 disjoint layers, A actions and fixed, unique initial and terminal states. The unknown transition kernel is fixed across episodes. At the start of episode k the environment chooses a loss table ℓ_k in [0,1] simultaneously with the learner's selection of a randomized Markov policy π_k. The learner samples a trajectory and observes the entire loss table at the end. Write q_k^c(s,a) for the visitation probability of each state-action pair under a comparator policy π_k^c and the true kernel. Let V=Σ_{k=2}^K ||q_k^c−q_{k−1}^c||_1 and T=KH. Define D_K as the cumulative difference between the expected episode losses under the learner's policies and under this comparator sequence. The comparator sequence may be chosen in hindsight.

$$
D_K\ \le\ \widetilde O\!\left(\sqrt{HSAT}+\sqrt{T(H+V)}\right)
$$

For every failure probability δ in (0,1), can a single algorithm achieve the displayed upper bound with probability at least 1−δ for arbitrary loss tables and comparator sequences, without knowing V? The authors identify an extra square-root factor in S in the first term of the upper bound relative to their lower bound. The tilde permits logarithmic factors in the model parameters and 1/δ.

## What the evidence establishes

- **Li et al. · Feb 2024** · [Theorems 2 and 3, p. 5](<https://www.pengzhao-ml.com/publication/AAAI%2724_linearMixture.pdf#page=5>) — The reported high-probability upper bound has first term S times the square root of HAT. The lower bound has first term the square root of HSAT. Their second term has the desired dependence on comparator occupancy variation.
- **Zhao et al. · Jul 2022** · [Theorems 1 and 2, p. 4](<https://proceedings.mlr.press/v162/zhao22c/zhao22c.pdf#page=4>) — With known transitions and full loss information, a comparator-adaptive algorithm achieves the square root of T(H+V) up to logarithms, with corresponding lower bounds.
- **Li et al. · Dec 2024** · [Theorem 1 and Remark 5, p. 10](<https://papers.neurips.cc/paper_files/paper/2024/file/656678aa961a99a6a3d59bfbf88daf77-Paper-Conference.pdf#page=10>) — The later linear-mixture result eliminates the extra state factor in its feature-dependent dynamic regret bound. Its leading term scales linearly with the feature dimension, which can be large for arbitrary tabular kernels.
- **Li & Tsuchiya · 26 Nov 2026** · [Theorem 5.1, p. 9](<https://arxiv.org/pdf/2611.36511v1#page=9>) — This bandit-feedback preprint gives a leading term H√(SAK), up to logs, where K is the episode count, and a large additive term polynomial in the model dimensions. It competes with one fixed policy.

The target concerns changing comparator policies, fixed transition dynamics and full loss feedback. Other questions concern changing transition kernels or losses observed only along the trajectory.

## Source

Long-Fei Li, Peng Zhao, Zhi-Hua Zhou · [Dynamic Regret of Adversarial MDPs with Unknown Transition and Linear Function Approximation](<https://www.pengzhao-ml.com/publication/AAAI%2724_linearMixture.pdf#page=5>) · AAAI 2024 · Remark 4 in The Tabular MDP Case (printed p. 13576), p. 5.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-386) · [All questions](../../../README.md)
