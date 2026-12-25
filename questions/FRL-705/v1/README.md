# Can online RL achieve dynamic performative optimality and sharp √(t_mix T) mixing-time regret in stateful performative MDPs without regularizer dominance?

FRL-705 · Revision 1 · Open question · Adapted from the formulation of 6 Oct 2025 · [FrontierRL](https://frontierrltheory.com/questions/frl-705.html)

Exploration › Stateful performative RL · Gradually shifting tabular performative MDPs · Performative optimality and mixing-time regret

Polynomial-time convergence to stateless performatively optimal policies currently requires strong regularizer dominance, while stateful and gradually shifting performative RL guarantees only stable fixed points or incurs epoch-freezing penalties. Achieving unregularized performative optimality and tight mixing-time regret in stateful performative MDPs remains open.

## Formulation

Consider a stateful performative tabular MDP in which deploying policy π_t in Π at round t drives the environment parameters M_t = (P_t, r_t) through an unknown controlled Markov transition M_{t+1} = T(M_t, π_t) (for instance P_{t+1} = (1 − α) P_t + α P(π_t)) with unknown mixing time t_mix, without imposing a large policy regularizer λ Ψ(π) dominating the performative sensitivity ε_perf. Let π_PO maximize stationary performative value V(π; M^∞(π)), and define dynamic performative regret Reg_dyn(T) = max_{π_{1:T}} ∑_{t=1}^T V(π_t; M_t(π_{1:t−1})) − ∑_{t=1}^T V(π̂_t; M_t(π̂_{1:t−1})).

$$
M_{t+1}=\mathcal{T}(M_t,\pi_t),\quad \mathrm{Reg}_{\mathrm{PO}}(T):=\sum_{t=1}^{T}\bigl(V(\pi_{\mathrm{PO}};M^{\infty}(\pi_{\mathrm{PO}}))-V(\hat{\pi}_t;M_t)\bigr)\le \widetilde{O}\bigl(\mathrm{poly}(S,A,H)\sqrt{t_{\mathrm{mix}}T}\bigr).
$$

First, in tabular performative MDPs without regularizer dominance (λ = 0 or λ ≪ ε_perf), is computing an ε-performative optimum NP-hard or PPAD-hard in general, or polynomial-time tractable under structural (e.g. affine) performative transitions? Second, for unknown stateful transitions T with unknown mixing time t_mix, can an online learner attain Õ(poly(S, A, H) √(t_mix T)) regret against π_PO—avoiding epoch-freezing T^(2/3) penalties—and characterize when non-stationary policy sequences strictly outperform π_PO?

## What the evidence establishes

- **Brown et al. · 8 Nov 2020** · [Section 2, Theorems 1–2, p. 3, and Discussion, p. 6, p. 6](<https://arxiv.org/pdf/2011.03885v1#page=6>) — Formalizes stateful performative prediction where population transitions depend on both the deployed model and prior distribution, proving fixed-point convergence under contraction.
- **Ray et al. · 19 Apr 2022** · [Section 3, Theorems 1–2, pp. 7–8, and Section 5, p. 11, p. 8](<https://arxiv.org/pdf/2204.08281v1#page=8>) — Analyzes epoch-based mixing wait schedules for decision-dependent risk minimization in geometrically decaying environments, requiring known decay parameters.
- **Mandal et al. · 30 Jun 2022** · [Section 3, Theorems 1–3, pp. 6–9, and Future work, p. 12, p. 12](<https://arxiv.org/pdf/2207.00046v1#page=12>) — Introduces Performative Reinforcement Learning and proves convergence to regularized performatively stable policies via occupancy-measure duality.
- **Rank et al. · 15 Feb 2024** · [Section 4, Theorems 1–2 and 4, pp. 5–6, p. 6](<https://arxiv.org/pdf/2402.09838v1#page=6>) — Extends performative RL to gradually shifting stateful environments via delayed repeated retraining, guaranteeing convergence only to performatively stable policies.
- **Chen & Huang · 6 Oct 2025** · [Theorem 1, p. 5, Theorem 2, p. 7, and Theorem 4, p. 10, p. 10](<https://arxiv.org/pdf/2510.04430v1#page=10>) — Achieves polynomial-time convergence to stateless performatively optimal policies via zeroth-order Frank–Wolfe under strong regularizer dominance, leaving unregularized and stateful settings open.

Algorithms converging only to performatively stable policies, stateless performative RL algorithms assuming regularizer-induced gradient dominance, or stateful schemes requiring known geometric decay rates and frozen mixing epochs do not settle unregularized stateful performative optimality.

## Source

Ziyi Chen, Heng Huang · [Achieve Performatively Optimal Policy for Performative Reinforcement Learning](<https://arxiv.org/pdf/2510.04430v1#page=10>) · arXiv 2510.04430v1 · Section 1, p. 1, Theorem 1, p. 5, and Theorem 4, p. 10.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-705) · [All questions](../../../README.md)
