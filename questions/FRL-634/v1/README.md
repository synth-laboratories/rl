# Can radically uncoupled learning converge in polynomial time to approximate CCE or CE in general-sum discounted Markov games?

FRL-634 · Revision 1 · Open question · Adapted from the formulation of 8 Apr 2022 · [FrontierRL](https://frontierrltheory.com/questions/frl-634.html)

Planning › Decentralized Markov games · General-sum discounted bandit play · Polynomial-time CCE convergence

Computing stationary Markov coarse correlated equilibria in general-sum discounted Markov games is PPAD-hard, whereas non-stationary Markov CCE can be computed in polynomial time with shared randomness. Without shared randomness or communication, can radically uncoupled learners still reach approximate CCE or CE in polynomial time?

## Formulation

Consider an m-player infinite-horizon γ-discounted general-sum tabular Markov game with S states, action sets of size at most A, rewards in [0, 1], and initial state distribution ρ. Each player runs a radically uncoupled bandit-feedback dynamic, updating her strategy at step t solely from her own observed state s_t, her own chosen action a_{i,t}, and her own realized reward r_{i,t}, with no shared randomness, no communication, and no observation of opponents' actions or payoffs.

$$
\max_{i\in[m]}\sup_{\pi'_i}\bigl(V_i^{\pi'_i,\sigma_{-i}}(\rho) - V_i^{\sigma}(\rho)\bigr) \le \varepsilon,\qquad T \le \operatorname{poly}\!\bigl(S, A, m, (1-\gamma)^{-1}, \varepsilon^{-1}\bigr).
$$

Does there exist a radically uncoupled learning algorithm with polynomial per-step computation whose empirical play distribution σ is an ε-approximate CCE (or CE) after polynomially many steps in S, A, m, 1/(1−γ), and 1/ε, or do computational or information-theoretic barriers forbid polynomial-time radically uncoupled convergence?

## What the evidence establishes

- **Daskalakis et al. · 8 Apr 2022** · [Section 1, pp. 2–6, and Theorem 3.1, p. 8, p. 3](<https://arxiv.org/pdf/2204.03991v1#page=3>) — Proves computing stationary Markov CCE in general-sum discounted games is PPAD-hard while giving a polynomial-time non-stationary CCE algorithm that requires shared randomness.
- **Erez et al. · 28 Jul 2022** · [Section 1, pp. 1–4, p. 4](<https://arxiv.org/pdf/2207.14211v1#page=4>) — Establishes decentralized regret minimization and equilibrium convergence in general-sum episodic Markov games under coordinated self-play schedules.
- **Cai et al. · 5 Mar 2023** · [Section 1, p. 5, and Theorem 3, p. 10, p. 5](<https://arxiv.org/pdf/2303.02738v1#page=5>) — Achieves uncoupled bandit-feedback last-iterate convergence in two-player zero-sum Markov games while highlighting general decentralized multi-agent convergence as open.

Algorithms that use a shared public random seed to synchronize non-stationary policies, communicate between episodes, or assume two-player zero-sum payoffs are excluded.

## Source

Constantinos Daskalakis, Noah Golowich, Kaiqing Zhang · [The Complexity of Markov Equilibrium in Stochastic Games](<https://arxiv.org/pdf/2204.03991v1#page=3>) · arXiv 2204.03991v1 · Section 1, pp. 2–6, and Section 5, p. 16, p. 3.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-634) · [All questions](../../../README.md)
