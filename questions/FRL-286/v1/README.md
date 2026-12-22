# How many moves are necessary to estimate every local reward?

FRL-286 · Revision 1 · Open question · Posed 13 Jul 2020 · [FrontierRL](https://frontierrltheory.com/questions/frl-286.html)

Exploration › Active reward estimation · Continuing communicating MDP · Uniform estimation steps

To estimate what every action pays in every state, an agent must reach many places repeatedly in a stochastic world. The existing sample budget includes a separate initial learning cost. How tightly does it describe the worst case?

## Formulation

Consider a finite communicating time-homogeneous MDP with S observable states and A actions per state. Transition probabilities are unknown. At a visited pair (s,a), the learner sees a reward drawn from a fixed distribution supported in [0,1] with mean r(s,a), conditionally independent of the past given (s,a). Starting at an arbitrary state, the learner controls one continuing trajectory without a simulator or resets. Let D bound the diameter, the maximum over ordered state pairs of the minimum expected hitting time under a stationary policy. Let N(S,A,D,ε) be the smallest step budget sufficient for some learner to return estimates of every local reward mean to absolute error at most ε simultaneously with probability at least 0.9 for every such MDP.

$$
\text{Determine }N(S,A,D,\epsilon),\quad N\le\widetilde O(DSA/\epsilon^2+D^{3/2}S^2A).
$$

The authors ask for lower bounds to assess their reward-mean estimation procedure. The displayed expression is GOSPRL’s upper bound. Which dependence on S, A, D and ε is necessary, and can the upper bound be improved? The diameter-bounded minimax model, confidence 0.9, and ε in (0,1/4) are editorial conventions. Consider parameter choices with a nonempty model class, and supply the learner D as an upper bound.

## What the evidence establishes

- **Tarbouriech et al. · 18 Nov 2021** · [Lemma 20, p. 37](<https://arxiv.org/pdf/2007.06437v2#page=37>) — The goal-oriented sample-collection algorithm GOSPRL gives the displayed sufficient step budget, up to logarithms, by navigating to undersampled state-action pairs until it has enough data for uniform reward estimation.
- **Tarbouriech et al. · 18 Nov 2021** · [Lemma 1 and Appendix D p. 23, first construction, p. 4](<https://arxiv.org/pdf/2007.06437v2#page=4>) — For prescribed state visit quotas b(s), a wheel construction with sufficiently large quotas gives travel cost of order Σ_s D_s b(s), where D_s is the maximal optimal hitting time to state s. This is a lower bound for mandated samples. Reward estimation allows any statistical estimator.
- **Tarbouriech & Lazaric · Apr 2019** · [Theorem 1 and Assumption 4 on p. 4, p. 5](<https://proceedings.mlr.press/v89/tarbouriech19a/tarbouriech19a.pdf#page=5>) — Under known, ergodic dynamics, FW-AME attains a normalized occupancy-loss excess of order t^(−1/3) up to logarithms for estimating state means. This addresses an allocation objective with different access assumptions and accuracy criterion.
- **Al-Marjani et al. · Jul 2023** · [Corollary 4, Section 3.2 on p. 9, p. 8](<https://proceedings.mlr.press/v195/al-marjani23a/al-marjani23a.pdf#page=8>) — COVGAME fulfills visit quotas using an instance-dependent coverage term and an additive learning cost in finite-horizon MDPs with a fixed episode start. The analysis compares GOSPRL but assumes episodic interaction.
- **Wang · 14 Oct 2026** · [Section 5.2 and Lemma C.4 on p. 23, p. 9](<https://arxiv.org/pdf/2610.20486v1#page=9>) — Wang bounds the startup cost of a quota-reward controller by D times the sum, over state-action pairs, of the smaller of D and the number of possible successor states, up to logarithms. The collection charge depends on balanced state-action flows. A balanced flow with mass at least one at every pair has minimum total mass at most SA(D+1). The stated collection guarantee uses a fixed affordable allocation.

Estimating only a near-optimal policy, querying arbitrary state-action pairs or resetting the trajectory would change the task.

## Source

Jean Tarbouriech, Matteo Pirotta, Michal Valko, Alessandro Lazaric · [A Provably Efficient Sample Collection Strategy for Reinforcement Learning](<https://arxiv.org/pdf/2007.06437v2#page=37>) · arXiv 2007.06437v2 · Appendix I.3.3–4, Lemma 20 and discussion, p. 37.

[Original formulation · July 2020, p. 31](<https://arxiv.org/pdf/2007.06437v1#page=31>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-286) · [All questions](../../../README.md)
