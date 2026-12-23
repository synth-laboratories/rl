# Does Delayed Q-learning keep its mistake bound with grouped states?

FRL-550 · Revision 1 · Open question · Adapted from the formulation of Jul 2018 · [FrontierRL](https://frontierrltheory.com/questions/frl-550.html)

Representation learning › Representation learning · Continuing discounted MDP with a supplied state partition · Number of timesteps with suboptimal continuation value

A state partition can keep optimal action values nearly unchanged while hiding transition differences within each group. Does Delayed Q-learning still learn efficiently when it sees only the group labels?

## Formulation

Take a finite discounted MDP with states S, actions A, rewards in [0,1] and discount γ in (0,1). A supplied map φ assigns each state to one of n groups. For any two states in the same group and every action, their optimal Q-values differ by at most η. Run the Delayed Q-learning algorithm of Strehl et al., Algorithm 1, along one continuing trajectory from an arbitrary initial state. Index its table, counters and learning flags by group and action. At each step feed it the observed reward and the next group label. It acts greedily with a fixed action tie order and receives only group labels and rewards. Its batch size and acceptance threshold can depend on n, the action count, γ, the target accuracy ε and the failure probability δ.

$$
|\{t\ge0: V^*(s_t)-V^{\mathcal A_t}(s_t)>\varepsilon\}|\le P(n,|A|,(1-\gamma)^{-1},\varepsilon^{-1},\delta^{-1})
$$

Do a universal positive constant c, a polynomial P and a rule for setting the two parameters exist such that this bound holds with probability at least 1−δ for every ground MDP, every supplied partition with η ≤ cε(1−γ)² and every initial state? Both ε and δ lie in (0,1). The continuation value at each step is the conditional expected return of the actual learning algorithm given its full current history, including internal counters, and the current ground state. The polynomial must be independent of the number of ground states.

## What the evidence establishes

- **Strehl et al. · Jun 2006** · [Algorithm 1, pp. 3–4 and Theorem 1, p. 4, p. 4](<https://www.hunch.net/~jl/projects/RL/Delayed_Q/icml06.pdf#page=4>) — Delayed Q-learning has a polynomial mistake bound on a continuing finite MDP with observed Markov states. The number of states in that result is the size of the actual Markov state space.
- **Li · Oct 2009** · [Section 8.2.3, Corollary 1, p. 200](<https://cs.brown.edu/~mlittman/theses/li.pdf#page=200>) — Li analyzes Delayed Q-learning with a small approximately Q-preserving abstraction in its induced abstract MDP. The analysis runs the learner on the abstract MDP's transition kernel.
- **Abel et al. · Jul 2018** · [Theorem 3.5 and Corollary 3.5.1, pp. 5–6, p. 5](<https://proceedings.mlr.press/v80/abel18a/abel18a.pdf#page=5>) — With round-robin tie breaking, R-Max can make arbitrarily many mistakes on projected observations. The corollary separates this observation model from running the learner on an induced MDP. The paper tests Delayed Q-learning empirically.
- **Dong et al. · 19 Feb 2020** · [Theorem 1, Eq. (13), p. 5](<https://arxiv.org/pdf/1912.06366v2#page=5>) — A different optimistic Q-learning algorithm gets a regret bound depending on the number of groups and the within-group optimal Q-value error. It uses stage-dependent tables in fixed-horizon episodes.

The learner sees the labels generated along a continuing trajectory. A simulator that samples next labels from a fixed mixture of states within each group provides different data. The approximation scale and deterministic tie rule specify this version of the question.

## Source

David Abel, Dilip Arumugam, Lucas Lehnert, Michael L. Littman · [State Abstractions for Lifelong Reinforcement Learning](<https://proceedings.mlr.press/v80/abel18a/abel18a.pdf#page=5>) · ICML 2018, PMLR 80 · Section 3.2, after Theorem 3.5, printed p. 14, p. 5.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-550) · [All questions](../../../README.md)
