# Can a learner with only episode totals match the known-dynamics regret guarantee?

FRL-292 · Revision 1 · Open question · Posed 6 Feb 2025 · [FrontierRL](https://frontierrltheory.com/questions/frl-292.html)

Learning theory › Aggregate feedback · Adversarial tabular MDP · Expected regret

When losses can change every episode, the total reveals little about which actions contributed to it. Can the learner attain the same regret upper bound available when its transition model is given?

## Formulation

A tabular episodic MDP has S states available at each of H stages, A actions and a fixed initial state, with S,A,H≥2. Its stage-dependent transition kernels are fixed across K episodes and unknown. An oblivious adversary chooses one loss in [0,1] for every episode, stage, state and action. At the start of an episode the learner uses previous observations to choose a possibly randomized Markov policy. It observes the state-action trajectory and the sum of its losses. Regret is the sum of the expected losses of the deployed policies minus the loss of the best single stage-dependent Markov policy in hindsight. Write R_K for this random regret.

$$
\inf_{\mathcal A}\sup_{P,\ell_{1:K}}\mathbb E[R_K]\le \widetilde O(H^2\sqrt{SAK})
$$

The authors ask for the optimal unknown-dynamics rate. Can this known-dynamics upper bound be attained uniformly when SA≥H², up to logarithmic factors? As an editorial benchmark for the leading term, require the displayed bound once K exceeds some fixed polynomial in S,A,H. Expectation is over the sampled trajectories and learner randomization. There is no computational restriction.

## What the evidence establishes

- **Lancewicki & Mansour · Jul 2025** · [Theorem 4.1, p. 5](<https://raw.githubusercontent.com/mlresearch/v267/main/assets/lancewicki25a/lancewicki25a.pdf#page=5>) — With known dynamics, a high-probability algorithm has regret of order H²√(SAK) plus H³√K up to logs. The first term dominates if SA≥H².
- **Lancewicki & Mansour · Jul 2025** · [Theorem 5.1, p. 7](<https://raw.githubusercontent.com/mlresearch/v267/main/assets/lancewicki25a/lancewicki25a.pdf#page=7>) — With unknown dynamics, the original policy optimization algorithm gives H³S√(AK) plus H⁴S³A, up to logs, with high probability.
- **Levy et al. · 17 Dec 2026** · [Theorem 6.1, p. 8](<https://arxiv.org/pdf/2611.36067v2#page=8>) — A later high-probability algorithm gives H^(5/2) times the square root of action count, episode count and total state-layer count. That count is at most HS here, giving H³√(SAK) up to logs.
- **Ito et al. · 27 Oct 2025** · [Theorem 3, with the normalization in Section 2.1 on pp. 4–5, p. 9](<https://arxiv.org/pdf/2510.17103v2#page=9>) — A method that adapts to both stochastic and adversarial losses gives worst-case expected regret up to logarithms of order H S_T√(AK)+S_T A√(HK)+H² S_T³A², where S_T is the total number of states across layers. The source caps the whole episode loss at one. Scaling its guarantee to unit-bounded individual losses introduces an extra factor H.

Reporting each visited loss separately changes the observation model, and fixing a single stochastic reward law changes the adversary.

## Source

Tal Lancewicki, Yishay Mansour · [Near-optimal Regret Using Policy Optimization in Online MDPs with Aggregate Bandit Feedback](<https://raw.githubusercontent.com/mlresearch/v267/main/assets/lancewicki25a/lancewicki25a.pdf#page=8>) · ICML 2025 · Section 6, discussion after Theorem 6.2, p. 8.

[Original formulation · February 2025 preprint, p. 13](<https://arxiv.org/pdf/2502.04004v1#page=13>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-292) · [All questions](../../../README.md)
