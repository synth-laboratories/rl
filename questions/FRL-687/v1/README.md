# What is the exact sample–communication trade-off for heterogeneity-adaptive linear speedup in asynchronous Markovian federated TD and Q-learning?

FRL-687 · Revision 1 · Open question · Adapted from the formulation of 4 Feb 2023 · [FrontierRL](https://frontierrltheory.com/questions/frl-687.html)

Optimization › Federated RL · Asynchronous heterogeneous MDPs · Sample-communication trade-off

Synchronous homogeneous generative federated Q-learning achieves an exact Θ(1/(1 − γ)) communication-round trade-off for linear speedup. For asynchronous single-trajectory Markovian federated TD and Q-learning under unknown transition heterogeneity ε_P, eliminating client-drift floors with matching communication lower bounds remains open.

## Formulation

Consider M federated agents interacting asynchronously along single Markovian trajectories (mixing time τ_mix) with distinct γ-discounted MDPs M_m = (S, A, P^{(m)}, r^{(m)}, γ) satisfying transition heterogeneity max_{m,m',s,a} ‖P^{(m)}(·|s,a) − P^{(m')}(·|s,a)‖_1 ≤ ε_P and reward heterogeneity at most ε_r. Agents execute E local steps per round and synchronize over R rounds with a central server using T samples per agent to estimate the average-environment linear TD fixed point θ̄^* or near-optimal policies.

$$
\max_{m,m',s,a}\bigl\|P^{(m)}(\cdot\mid s,a)-P^{(m')}(\cdot\mid s,a)\bigr\|_1\le \varepsilon_P,\qquad \mathcal{E}=\widetilde{O}\!\Bigl(\frac{1}{MT}\Bigr),\quad R=\widetilde{\Theta}\!\Bigl(\frac{\tau_{\mathrm{mix}}}{1-\gamma}\Bigr).
$$

First, does there exist a communication-efficient asynchronous Markovian federated TD or Q-learning algorithm that eliminates O(E^2 ε_P^2) client-drift bias without knowing ε_P, achieving simultaneous 1/M variance speedup and R = Õ(τ_mix/(1 − γ)) communication rounds? Second, what is the exact information-theoretic communication-round lower bound R_min(ε, γ, τ_mix, ε_P, M) under asynchronous Markovian sampling and environmental heterogeneity?

## What the evidence establishes

- **Wang et al. · 4 Feb 2023** · [Section 4, Theorems 1–2, pp. 6–9, and Section 7, Conclusion, pp. 12–13, p. 12](<https://arxiv.org/pdf/2302.02212v1#page=12>) — Analyzes federated linear TD(0) under Markovian sampling and environmental heterogeneity, achieving linear speedup up to a heterogeneity bias floor and leaving drift elimination and sharp communication trade-offs open.
- **Woo et al. · 18 May 2023** · [Section 3, Theorem 1, p. 7, and Section 4, Theorem 2, p. 11, p. 11](<https://arxiv.org/pdf/2305.10697v1#page=11>) — Proves linear speedup in federated synchronous and asynchronous Q-learning when agents share identical transition kernels under heterogeneous behavior policies.
- **Zheng et al. · 22 Dec 2023** · [Section 4, Theorem 4.1, p. 9, and Section 5, Theorem 5.1, p. 11, p. 9](<https://arxiv.org/pdf/2312.15023v1#page=9>) — Establishes linear regret speedup with logarithmic communication cost for federated episodic Q-learning in homogeneous tabular MDPs.
- **Salgia & Chi · 30 Aug 2024** · [Section 3, Theorem 1, p. 7, and Section 4, Theorem 2, pp. 10–11, p. 11](<https://arxiv.org/pdf/2408.16981v1#page=11>) — Settles the exact Θ(1/(1 − γ)) sample–communication trade-off in synchronous homogeneous generative-model federated Q-learning via Fed-DVR-Q and a matching converse.
- **Hwang & Hong · 19 Jul 2025** · [Section III, Remark 1, p. 4, and Section IV, Theorem 1, p. 6, p. 6](<https://arxiv.org/pdf/2507.14487v1#page=6>) — Studies robust federated Q-learning under environmental heterogeneity without establishing tight communication lower bounds or drift-free Markovian linear speedup.

Synchronous generative-model bounds, homogeneous-transition settings with only behavioral heterogeneity, and algorithms whose error retains an irreducible O(E^2 ε_P^2) client-drift floor unless E = 1 do not settle the asynchronous heterogeneous frontier.

## Source

Han Wang, Aritra Mitra, Hamed Hassani, George J. Pappas, James Anderson · [Federated Temporal Difference Learning with Linear Function Approximation under Environmental Heterogeneity](<https://arxiv.org/pdf/2302.02212v1#page=12>) · arXiv 2302.02212v1 · Section 4, Theorems 1–2, pp. 6–9, and Section 7, Conclusion, pp. 12–13.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-687) · [All questions](../../../README.md)
