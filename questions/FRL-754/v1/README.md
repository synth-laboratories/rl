# What is the minimax test-time meta-RL regret under λ-separation, and what minimal identifiability conditions yield sublinear-in-tasks logarithmic regret?

FRL-754 · Revision 1 · Open question · Adapted from the formulation of 4 Jun 2024 · [FrontierRL](https://frontierrltheory.com/questions/frl-754.html)

Exploration › Minimax test-time meta-RL regret and identifiability · Fixed-test-task meta-RL over λ-separated episodic MDP families · Minimax (M, λ) test-time regret and minimal sublinear-in-M conditions

When a meta-RL agent knows a λ-separated family of M episodic MDPs from meta-training, test-time regret over H episodes is bounded between Ω(T M log H / λ) and O(T M^2 log(M H) / λ^4). Closing this M / λ^3 gap—and characterizing the weakest structural identifiability conditions yielding o(M) log H test-time regret without precomputed revealing policies—remains open.

## Formulation

A meta-RL agent knows a finite family M = {M_1, ..., M_M} of T-step episodic MDPs satisfying λ-separation: every distinct pair (M_i, M_j) admits a state-action pair (s, a) with ‖p_i(· | s, a) − p_j(· | s, a)‖_1 ≥ λ. At test time, nature fixes an unknown task M_{i*} in M for H episodes and the agent minimizes cumulative test-time regret R_H(M_{i*}, A) = ∑_{h=1}^H (V*_{i*} − V^{π_h}_{i*}).

$$
\Omega\Bigl(\frac{T M \log H}{\lambda}\Bigr)\le \inf_{\mathcal{A}}\sup_{M\in\mathcal{M}} R_H(M,\mathcal{A})\le O\Bigl(\frac{T M^2\log(M H)}{\lambda^4}\Bigr).
$$

First, what is the exact minimax dependence on (M, λ) for test-time meta-RL regret under plain λ-separation, and can online test-time exploration eliminate meta-trained precomputed revealing policies? Second, what minimal structural or trajectory-level identifiability conditions on M (beyond finite small-policy-class strong identifiability and clustering) are necessary and sufficient for R_H = O(poly(T, λ^(−1)) · o(M) · log H) over huge or continuous task families?

## What the evidence establishes

- **Kwon et al. · 9 Feb 2021** · [Sections 3–4, pp. 5–9, p. 6](<https://arxiv.org/pdf/2102.04939v1#page=6>) — Establishes regret guarantees and lower bounds for latent MDPs where the latent context redraws each episode under separation conditions, rather than fixed-task test-time meta-RL adaptation.
- **Chen et al. · 13 Mar 2022** · [Theorems 1–4, pp. 6–8, p. 6](<https://arxiv.org/pdf/2110.03239v2#page=6>) — Proves the O(T M^2 log(M H) / λ^4) Identify-then-Commit upper bound for sim-to-real transfer under λ-separation using history-dependent identification.
- **Chen et al. · Jun 2024** · [Section 1, pp. 1–6, p. 5](<https://proceedings.mlr.press/v247/chen24c/chen24c.pdf#page=5>) — Sharpens learning and planning rates in strongly separated latent MDPs with per-episode latent draws, without closing the fixed-test-task meta-RL M / λ^3 gap.
- **Mutti & Tamar · 4 Jun 2024** · [Theorem 4.1, pp. 5–6, Definition 2, p. 6, and Section 6, pp. 8–9, p. 8](<https://arxiv.org/pdf/2406.02282v1#page=8>) — Proves the Ω(T M log H / λ) test-time lower bound, introduces strong identifiability for sublinear-in-M logarithmic regret, and explicitly leaves the M / λ^3 minimax gap, precomputed revealing policy removal, and minimal identifiability conditions open.

Latent-MDP analyses where the hidden task redraws every episode rather than staying fixed at test time, pretraining-phase task-complexity bounds, or algorithms relying on restrictive strong-identifiability clustering assumptions do not settle the minimax gap or minimal identifiability characterization.

## Source

Mirco Mutti, Aviv Tamar · [Test-Time Regret Minimization in Meta Reinforcement Learning](<https://arxiv.org/pdf/2406.02282v1#page=8>) · ICML 2024 · arXiv 2406.02282v1 · Sections 4–5, pp. 5–6, and Section 6, pp. 8–9.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-754) · [All questions](../../../README.md)
