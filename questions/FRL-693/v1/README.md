# What is the exact communication–sample Pareto frontier for decentralized multi-agent Markov games with linear speedup and polynomial agent scaling?

FRL-693 · Revision 1 · Open question · Adapted from the formulation of 13 Feb 2023 · [FrontierRL](https://frontierrltheory.com/questions/frl-693.html)

Exploration › Multi-agent Markov games · Decentralized parallel cohorts · Communication-sample Pareto frontier

Decentralized V-learning and independent linear Markov-game algorithms broke the exponential curse of multiagency for single-cohort CCE and Markov potential games. Pinning down the exact communication–sample Pareto frontier—achieving simultaneous 1/M cohort linear speedup, poly(m, H, S, A_max) sample complexity, and matching communication lower bounds—remains open.

## Formulation

Consider an m-player episodic Markov game G = (S, {A_i}_{i=1}^m, H, P, {r_i}_{i=1}^m) with A_max = max_i |A_i| (or per-player linear feature dimension d_i), played across M parallel decentralized cohorts or over a connected peer-to-peer graph G_comm (spectral gap γ_comm) for K episodes per cohort under a budget of R synchronization rounds (or B total bits). The objective is an ε-approximate Markov Coarse Correlated Equilibrium (CCE), Markov Correlated Equilibrium (CE), or Markov Nash Equilibrium (in zero-sum or Markov potential games) without exponential ∏_i |A_i| scaling.

$$
K_{\mathrm{cohort}}=\widetilde{O}\!\Bigl(\frac{\operatorname{poly}(m,H,S,A_{\max})}{M\,\varepsilon^2}\Bigr)\ \text{with}\ R=O\bigl(\operatorname{poly}(H)\log(MK)\bigr)\ \text{for Markov CE/NE}.
$$

Determine the exact information-theoretic communication–sample Pareto frontier (K_cohort, R, B) for learning ε-approximate Markov CE, CCE, and zero-sum or potential-game Markov Nash equilibria with polynomial-in-m sample complexity and 1/M linear speedup across M cohorts (and characterize dependence on γ_comm over peer-to-peer graphs). In particular, determine whether logarithmic-in-K communication suffices or multi-player equilibrium coordination imposes a strictly larger communication lower bound growing with m or 1/ε.

## What the evidence establishes

- **Maheshwari et al. · 29 May 2022** · [Section 3, Theorem 3.3, p. 12, and Section 5, Conclusions, p. 15, p. 12](<https://arxiv.org/pdf/2205.14590v1#page=12>) — Establishes convergence of fully independent decentralized learning dynamics in infinite-horizon discounted Markov potential games without communication–sample lower bounds.
- **Wang et al. · 13 Feb 2023** · [Section 1, p. 2, Section 4, Theorem 2, p. 6, and Section 6, Conclusion, pp. 11–12, p. 12](<https://arxiv.org/pdf/2302.06606v1#page=12>) — Breaks the curse of multiagency in decentralized MARL with function approximation for CCE while leaving sharper sample bounds and multi-cohort communication trade-offs open.
- **Dai et al. · 11 Feb 2024** · [Section 3, Theorems 3.1–3.2, pp. 5–6, and Section 4, Theorems 4.1–4.2, p. 9, p. 9](<https://arxiv.org/pdf/2402.07082v1#page=9>) — Refines sample complexity to Õ(ε^{−2}) for Markov games with independent linear function approximation without establishing multi-cohort linear speedup or communication lower bounds.

Single-cohort (M = 1) uncoupled algorithms without communication lower bounds, centralized joint-action estimators scaling with ∏_i |A_i|, and single-agent federated Q-learning converses do not settle the multi-player Markov-game communication frontier.

## Source

Yuanhao Wang, Qinghua Liu, Yu Bai, Chi Jin · [Breaking the Curse of Multiagency: Provably Efficient Decentralized Multi-Agent RL with Function Approximation](<https://arxiv.org/pdf/2302.06606v1#page=12>) · arXiv 2302.06606v1 · Section 1, p. 2, and Section 6, Conclusion, pp. 11–12, p. 12.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-693) · [All questions](../../../README.md)
