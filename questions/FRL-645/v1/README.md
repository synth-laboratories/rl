# What is the trajectory-based sample complexity and unregularized identifiability of feasible reward sets in multi-agent inverse RL?

FRL-645 · Revision 1 · Open question · Adapted from the formulation of 22 Nov 2024 · [FrontierRL](https://frontierrltheory.com/questions/frl-645.html)

Imitation learning › Multi-agent inverse RL · Trajectory-based Markov games · Feasible-set Hausdorff complexity

Feasible reward set recovery in multi-agent inverse RL has been analyzed only under a generative model with entropy regularization. Using only trajectory rollouts without a simulator, can an algorithm recover the multi-agent feasible reward set without paying an exponential-in-players joint-action penalty, and when are unregularized strategic types identifiable?

## Formulation

Let G = (S, (A_i)_{i=1}^m, P, H) be an m-player episodic tabular Markov game without rewards, where players follow an equilibrium joint policy π^E (Nash equilibrium, CCE, or regularized QRE) under unknown rewards R^* = (R_1^*, …, R_m^*) in [0, 1]. Let R_G(π^E) denote the multi-agent feasible reward set rationalizing π^E. The learner observes N expert trajectories from π^E and optionally K online rollout episodes (with no generative simulator resets) and outputs an estimate R̂ evaluated in Hausdorff distance d_H(R̂, R_G(π^E)) ≤ ε.

$$
d_H\!\bigl(\widehat{\mathcal{R}},\, \mathcal{R}_{\mathcal{G}}(\boldsymbol{\pi}^E)\bigr) \le \varepsilon,\qquad N + K \le \operatorname{poly}\!\bigl(m, S, A_{\max}, H, \varepsilon^{-1}, \log\delta^{-1}\bigr).
$$

Can a trajectory-based (non-generative) learner recover the multi-agent feasible reward set within Hausdorff error ε in sample complexity polynomial in m and A_max rather than the joint-action product ∏_i A_i, and what minimal active or multi-environment perturbations identify unregularized rewards and strategic type (competitive versus cooperative)?

## What the evidence establishes

- **Schlaginhaufen & Kamgarpour · Jul 2023** · [Theorem 4.5, p. 5, and Theorem 4.12, p. 6, p. 5](<https://proceedings.mlr.press/v202/schlaginhaufen23a/schlaginhaufen23a.pdf#page=5>) — Characterizes feasible reward sets and transfer identifiability in single-agent constrained MDPs via convex duality and environment perturbations.
- **Freihaut & Ramponi · 22 Nov 2024** · [Section 5, p. 7, and Section 7, p. 11, p. 11](<https://arxiv.org/pdf/2411.15046v1#page=11>) — Formalizes the multi-agent feasible reward set and derives generative-model sample complexity under entropy regularization, leaving non-generative rollouts and unregularized equilibria open.
- **Bergerault et al. · 15 Oct 2026** · [Section 6, Future directions, p. 13, p. 13](<https://arxiv.org/pdf/2610.21912v1#page=13>) — Studies reward learning in two-player strategic games and highlights principled exploration over dynamic multi-agent games as an open problem.

Single-agent IRL (m = 1) and generative-model uniform sampling over all joint state-action tuples are excluded. Entropy-regularized QRE assumptions that ensure unique log-policy inversion do not settle unregularized Nash/CCE ambiguity.

## Source

Till Freihaut, Giorgia Ramponi · [On Feasible Rewards in Multi-Agent Inverse Reinforcement Learning](<https://arxiv.org/pdf/2411.15046v1#page=11>) · arXiv 2411.15046v1 · Section 5, p. 7, and Section 7, Conclusion and future work, p. 11.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-645) · [All questions](../../../README.md)
