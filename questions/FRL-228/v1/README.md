# Can a planner optimize a logged model without an extra state-count penalty?

FRL-228 · Revision 1 · Conjecture · Posed 25 Mar 2021 · [FrontierRL](https://frontierrltheory.com/questions/frl-228.html)

Learning theory › Offline model fitting · Logged episodes · Policy gap

A fitted model can evaluate a fixed policy at a rate set by how well the log covers each state and action. Does optimizing the same model require extra data as the state space grows?

## Formulation

Consider an H-step tabular MDP with S states, A actions and a supplied start distribution. The unknown transition and reward laws are time homogeneous. Rewards are nonnegative and sum to at most 1 almost surely under every policy. A known or unknown behavior policy provides K episodes of H transition and reward tuples each. Each state-action pair has at least KHdₘ visits in the pooled log, with dₘ positive. The planner pools all visits to estimate transition frequencies and mean rewards, then computes an exact empirical-optimal stage-dependent Markov policy. Keep the minimum-data condition K = Ω̃(1/dₘ) from Theorem 3.

$$
V^\star-V^{\widehat\pi_\mathrm{plug\text{-}in}}\le \widetilde O\!\left((Kd_m)^{-1/2}\right)
$$

For every confidence level δ, does this planner achieve the bound with probability at least 1−δ under the stated count condition? Suppressed logarithms may involve K, H, S, A and 1/δ. The authors conjecture that the factor S in their additive term can be removed. That term already fits within the square-root rate once Kdₘ exceeds S² by logarithmic factors.

## What the evidence establishes

- **Ren et al. · Dec 2021** · [Theorems 3 and 4, p. 8](<https://proceedings.neurips.cc/paper_files/paper/2021/file/8396b14c5dff55d13eea57487bf8ed26-Paper.pdf#page=8>) — The empirical optimum attains the square-root rate plus S/(Kdₘ) up to logs. For any planner, some fully covered instance incurs a gap of order 1/√(Kdₘ) with constant probability.
- **Ren et al. · Dec 2021** · [Theorem 1, p. 6](<https://proceedings.neurips.cc/paper_files/paper/2021/file/8396b14c5dff55d13eea57487bf8ed26-Paper.pdf#page=6>) — The same empirical model achieves the square-root rate for evaluating a policy fixed before the data are observed.
- **Yin & Wang · Dec 2021** · [Corollary 4.2, p. 7](<https://proceedings.neurips.cc/paper_files/paper/2021/file/6b3c49bdba5be0d322334e30c459f8bd-Paper.pdf#page=7>) — Local uniform analysis controls the empirical optimum for known rewards and stationary transitions. Its additive term depends on S and carries a polynomial horizon factor even for reward tables scaled by 1/H.
- **Li et al. · 8 Mar 2024** · [Theorem 3, p. 19](<https://arxiv.org/pdf/2204.05275v4#page=19>) — Pessimistic value iteration attains the minimax rate across accuracy levels for stage-varying MDPs with clipped comparator coverage. It uses stagewise estimation and a different planner.

Pessimistic planning changes the learner, and a model with stage-varying transitions changes which observations can be pooled.

## Source

Tongzheng Ren, Jialian Li, Bo Dai, Simon S. Du, Sujay Sanghavi · [Nearly Horizon-Free Offline Reinforcement Learning](<https://proceedings.neurips.cc/paper_files/paper/2021/file/8396b14c5dff55d13eea57487bf8ed26-Paper.pdf#page=8>) · NeurIPS 2021 · Section 5.2, first remark after Theorem 4, p. 8.

[Original formulation · March 2021 preprint, p. 12](<https://arxiv.org/pdf/2103.14077v1#page=12>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-228) · [All questions](../../../README.md)
