# Can players plan an equilibrium efficiently with informative private signals?

FRL-090 · Revision 1 · Open question · Posed Feb 2023 · [FrontierRL](https://frontierrltheory.com/questions/frl-090.html)

Partial observability › Private observations · Known partially observable games · Equilibrium planning time

Each player has an informative sensor for the shared state and keeps their observations and actions private. Is that enough to compute a coarse correlated equilibrium efficiently?

## Formulation

A planner knows a finite-horizon tabular general-sum partially observable Markov game. At each stage h, the state emits a joint observation, each player privately sees their component, and the players act simultaneously. Player i knows its own observation and action history. Its stage reward in [0,1] is a known function of its observation. For every i and h, its marginal sensor Oᵢ,ₕ satisfies ‖Oᵢ,ₕ(b−b′)‖₁ ≥ γ‖b−b′‖₁ for all state beliefs b,b′. Before play a device samples a joint tuple of deterministic local policies from σ and privately assigns one policy to each player. There are no further messages. Let Vᵢ denote expected total reward.

$$
\max_i\sup_{\pi'_i}\{V_i(\pi'_i,\sigma_{-i})-V_i(\sigma)\}\le\epsilon
$$

For fixed positive γ and every positive ε, can a planner find σ with quasipolynomial time for planning, the initial policy draw and each action, in the model description length and 1/ε? The deviation is any local policy chosen before seeing the private draw. The time target follows the public-history result. The local reward and pre-play device conventions specify the private execution model.

## What the evidence establishes

- **Rohatgi · Feb 2023** · [Theorem 6.5, p. 63](<https://dspace.mit.edu/server/api/core/bitstreams/60f0e5db-6093-4e5f-81c9-79ad1c47e325/content#page=63>) — Quasipolynomial planning for a coarse correlated equilibrium is possible when the observation and joint action history are shared.
- **Liu & Zhang · 12 Mar 2026** · [Proposition 7 and Theorem 3, p. 12, p. 41](<https://arxiv.org/pdf/2308.08705v5#page=41>) — Jointly informative observations alone allow PSPACE-hard games without sharing. The hardness guarantees joint separation, with no guarantee on each player’s sensor. The quasipolynomial planner uses specified sharing structures.
- **Liu et al. · Nov 2022** · [Theorem 7 and Corollary 8, p. 7](<https://proceedings.neurips.cc/paper_files/paper/2022/file/743459dae9b2c5d2904e5432d5298128-Paper-Conference.pdf#page=7>) — Centralized self-play learns a coarse correlated equilibrium with polynomial sample complexity under single-step joint weak revealing. The normal-form computation ranges over full local policies.
- **Jordan & Kamgarpour · 7 Nov 2026** · [Theorem 1, p. 9](<https://arxiv.org/pdf/2605.06377v3#page=9>) — Independent learning reaches approximate Nash equilibrium with decoupled local states and dynamics, potential structure and additional assumptions on filtering and visits.

Sharing the observation and action histories during play gives each player a different information set.

## Source

Dhruv Rohatgi · [Computationally Efficient Reinforcement Learning under Partial Observability](<https://dspace.mit.edu/server/api/core/bitstreams/60f0e5db-6093-4e5f-81c9-79ad1c47e325/content#page=60>) · MIT S.M. thesis · Chapter 6, On the decentralized setting, p. 60.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-090) · [All questions](../../../README.md)
