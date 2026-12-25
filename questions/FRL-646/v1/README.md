# What is the exact network-topology and instance-dependent scaling of the transient cost of learning in multi-queue queueing bandits?

FRL-646 · Revision 1 · Open question · Adapted from the formulation of 15 Aug 2023 · [FrontierRL](https://frontierrltheory.com/questions/frl-646.html)

Markov chains › Queueing bandits · Multi-queue bipartite networks · Transient cost of learning

In single-queue multi-server queueing bandits with traffic slackness ε, the worst-case transient cost of learning (TCLQ) is tight at Θ̃(K/ε). For general multi-queue multi-server networks, known upper bounds incur loose polynomial factors in network size and 1/ε, and instance-dependent TCLQ bounds remain open. What is the exact network scaling?

## Formulation

Consider a discrete-time queueing network with N queues, K servers, and bipartite compatibility graph G = ([N] ∪ [K], E). Jobs arrive independently to queue i with rate λ_i, and server j serves at most one compatible queue i with unknown service probability μ_{i,j} in [0, 1]. Assume the arrival vector λ lies strictly inside the stability region Λ(μ) with traffic slackness ε greater than 0. The transient cost of learning of policy π is TCLQ(π; λ, μ) = sup_{T ≥ 1} (1/T) ∑_{t=1}^T E_π[∑_{i=1}^N Q_i(t)].

$$
\mathrm{TCLQ}^*(\mathcal{G}, \varepsilon) := \inf_{\pi}\sup_{(\boldsymbol{\lambda},\boldsymbol{\mu})\in\mathcal{I}(\mathcal{G},\varepsilon)} \sup_{T\ge 1}\frac{1}{T}\sum_{t=1}^{T}\mathbb{E}_\pi\!\left[\sum_{i=1}^{N} Q_i(t)\right].
$$

For general multi-queue bipartite compatibility networks G with traffic slackness ε, determine the tight minimax scaling of TCLQ^*(G, ε) in (N, K, |E|, 1/ε)—specifically whether linear scaling Õ(|E|/ε) holds or multi-queue bottlenecks force a worse exponent in 1/ε—and characterize the instance-dependent TCLQ analogous to Lai–Robbins.

## What the evidence establishes

- **Krishnasamy et al. · 21 Apr 2016** · [Section 1, p. 5, Section 4, p. 16, and Section 7, p. 35, p. 16](<https://arxiv.org/pdf/1604.06377v1#page=16>) — Introduces queueing bandits and highlights designing a single adaptive algorithm with optimal early-stage transient and late-stage queue-regret scaling as an open question.
- **Freund et al. · 15 Aug 2023** · [Theorems 1–3, p. 10, and Theorem 4, p. 19, p. 10](<https://arxiv.org/pdf/2308.07817v1#page=10>) — Proves tight Θ̃(K/ε) worst-case TCLQ for single-queue systems and non-tight polynomial bounds for multi-queue networks, leaving exact network topology and instance-dependent scaling open.
- **Bae & Lee · 8 Jun 2026** · [Section 5, Discussion, p. 11, p. 11](<https://arxiv.org/pdf/2606.09668v1#page=11>) — Achieves rate-optimal Õ(T^(−1/2)) asymptotic queue-length regret in contextual queueing bandits while noting tight parameter-dependent lower bounds remain open.

Single-queue multi-server systems (N = 1) are already settled at Θ̃(K/ε). Asymptotic large-T queue-length regret bounds that ignore the finite-time transient peak backlog do not resolve TCLQ.

## Source

Daniel Freund, Thodoris Lykouris, Wentao Weng · [The Transient Cost of Learning in Queueing Systems](<https://arxiv.org/pdf/2308.07817v1#page=10>) · arXiv 2308.07817v1 · Section 3.3, Theorems 1–3, p. 10, and Section 4, Theorem 4, p. 19.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-646) · [All questions](../../../README.md)
