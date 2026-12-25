# What is the sharp objective-dimension scaling in preference-free online multi-objective MDPs, and what is the complexity of globally recovering deterministic non-convex or linear-MDP Pareto fronts?

FRL-722 · Revision 1 · Open question · Adapted from the formulation of 24 Jul 2024 · [FrontierRL](https://frontierrltheory.com/questions/frl-722.html)

Exploration › Multi-objective reinforcement learning · Preference-free online tabular and linear vector-valued MDPs · Minimax sample complexity and global Pareto recovery

Preference-free online multi-objective RL recovers the stochastic Pareto frontier at Õ(ε^(−2)) via Tchebycheff scalarization with suboptimal polynomial dependence on objective count m and horizon H, while actor-critic methods guarantee only Pareto stationarity. Pinning down the minimax dependence on m and H—and global deterministic non-convex or linear-MDP Pareto recovery—remains open.

## Formulation

Let M = (S, A, P, r, H) be an unknown episodic tabular or d-dimensional linear MDP with m-dimensional vector rewards r_h : S × A → [0, 1]^m and vector value V^π in [0, H]^m. Let P(Π) be the Pareto frontier of either randomized Markov policies Π_R or deterministic Markov policies Π_D. After K preference-free online episodes (no generative model), the learner outputs a policy map π̂(·) achieving an ε-Hausdorff cover of P(Π) or ε-optimality across all linear and Tchebycheff preference vectors w in Δ_m.

$$
K^*(S,A,H,m,\varepsilon)=\widetilde{\Theta}\!\bigl(\mathrm{poly}(S,A,H)\cdot g(m)\cdot \varepsilon^{-2}\bigr),\qquad g(m)=\min\{S,\log m\}\ \text{vs.}\ \mathrm{poly}(m).
$$

In preference-free online tabular MORL without a generative model, what is the exact minimax sample complexity in (S, A, H, m, ε) for recovering an ε-cover of the randomized Pareto front under linear and Tchebycheff scalarizations—in particular, does m enter only as min{S, log m} or polynomially? In linear MDPs and deterministic-policy MORL Π_D (whose Pareto front is non-convex), what is the statistical and computational complexity of global ε-Pareto front recovery?

## What the evidence establishes

- **Zahavy et al. · 1 Jun 2021** · [Section 2, pp. 2–3, and Section 3, Theorem 1, p. 4, p. 4](<https://arxiv.org/pdf/2106.00661v1#page=4>) — Establishes convexity of the randomized policy value polytope in vector-valued and convex MDPs, contrasting tractable stochastic mixtures with non-convex deterministic policies.
- **Zhou et al. · 5 May 2024** · [Section 4, Theorems 3 & 5, pp. 6–7, and Section 6, p. 9, p. 9](<https://arxiv.org/pdf/2405.03082v1#page=9>) — Proves finite-time O(ε^(−2)) sample complexity for multi-objective actor-critic (MOAC) only to local Pareto stationarity rather than global Pareto optimality.
- **Qiu et al. · 24 Jul 2024** · [Section 4, Proposition 4.1, p. 8, Discussion, p. 12, and Sections 6–7, Theorems 6.3 & 7.6, pp. 17–21, p. 12](<https://arxiv.org/pdf/2407.17466v1#page=12>) — Develops preference-free online Tchebycheff MORL over stochastic policies at Õ(ε^(−2)) with polynomial (m, H) overhead and explicitly leaves deterministic-policy Pareto algorithms open.

Generative-model bounds, single-preference scalarized RL, or local Pareto-stationarity guarantees that do not bound global distance to the Pareto frontier do not resolve the problem.

## Source

Shuang Qiu, Dake Zhang, Rui Yang, Boxiang Lyu, Tong Zhang · [Traversing Pareto Optimal Policies: Provably Efficient Multi-Objective Reinforcement Learning](<https://arxiv.org/pdf/2407.17466v1#page=12>) · arXiv 2407.17466v1 · Section 1, p. 2, Section 4, p. 12, and Section 9, p. 24.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-722) · [All questions](../../../README.md)
