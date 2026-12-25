# Can constrained nonlinear Model Predictive Control with learned dynamics simultaneously guarantee recursive feasibility, reference-free terminal design, and tight dynamic regret?

FRL-841 · Revision 1 · Open question · Adapted from the formulation of 22 Oct 2022 · [FrontierRL](https://frontierrltheory.com/questions/frl-841.html)

Planning › Recursively feasible bounded-regret constrained nonlinear MPC · Constrained time-varying nonlinear receding-horizon control with learned dynamics · Simultaneous hard feasibility, reference-free terminal design and tight dynamic regret

Perturbation-based MPC analysis yields exponentially decaying dynamic regret globally for unconstrained LTV systems, but in constrained nonlinear systems it assumes recursive feasibility and requires terminal states inside a ball around the unknown clairvoyant optimal trajectory. Unifying hard recursive feasibility, reference-free terminal design, and tight dynamic regret under learned dynamics remains open.

## Formulation

Consider constrained time-varying nonlinear online optimal control minimizing ∑_{t=0}^{T−1} f_t(x_t, u_t; ξ_t*) + F_T(x_T; ξ_T*) subject to x_{t+1} = g_t(x_t, u_t; ξ_t*) and hard constraints (x_t, u_t) in C_t(ξ_t*), where ξ_t* encodes unknown or learned dynamics, costs, and disturbances. At step t, receding-horizon MPC_k uses imperfect k-step predictions ξ_{t:t+k|t} with squared errors P(τ) = ∑_t ‖ξ_{t+τ|t} − ξ_{t+τ}*‖^2 to solve a constrained k-step finite-time optimal control problem with terminal cost F_{t+k}.

$$
\forall t\in[T]:\ (x_t,u_t)\in\mathcal{C}_t\ \text{(recursively feasible, no }x^*_{t+k}\text{ oracle)}\ \wedge\ \mathrm{Reg}_T^{\mathrm{dyn}}(\mathrm{MPC}_k)\le O\bigl(\mathrm{Err}(\hat{g}_{0:T},k)+\lambda^{2k}T\bigr).
$$

Design an online receding-horizon MPC scheme for constrained nonlinear plants with learned dynamics and prediction errors—and extend it to partial observability—that simultaneously (1) avoids oracle terminal proximity to the unknown offline optimal trajectory x*_{t+k}, (2) provably guarantees recursive feasibility and hard constraint satisfaction at every step under online model updates, and (3) attains tight dynamic regret scaling with discounted prediction error plus exponentially decaying horizon truncation λ^{2k} T, while clarifying structural conditions under which nominal controllers stabilize unknown plants.

## What the evidence establishes

- **Recht · 10 Nov 2018** · [Section 5.2, Figure 3, p. 18, p. 18](<https://arxiv.org/pdf/1806.09460v2#page=18>) — Illustrates nominal-controller instability on unknown dynamics and poses finding reasonable structural assumptions under which nominal or certainty-equivalent controllers stabilize unknown plants as a central open problem.
- **Waarde et al. · 7 May 2020** · [Theorems 1–2, pp. 2–4, and Section IV, pp. 5–6, p. 4](<https://arxiv.org/pdf/2002.01023v2#page=4>) — Proves direct state-space and multi-trajectory versions of Willems' Fundamental Lemma foundational to data-driven behavioral linear predictive control and LQR, without addressing constrained nonlinear dynamics or online dynamic regret.
- **Lin et al. · 22 Oct 2022** · [Theorems 4.1–4.2, pp. 8–9, Theorem 5.1 and Limitations, pp. 9–10, and Appendix, p. 15, p. 10](<https://arxiv.org/pdf/2210.12312v1#page=10>) — Establishes global perturbation-based dynamic regret for unconstrained LTV MPC and local dynamic regret for constrained nonlinear MPC, explicitly leaving reference-free terminal design, joint recursive feasibility, and partial observability open.
- **Shakeri et al. · 31 Mar 2026** · [Section III, p. 3, p. 3](<https://arxiv.org/pdf/2603.29283v1#page=3>) — Analyzes receding-horizon policy gradient for polytopic linear controller synthesis via backward stage decomposition, leaving general constrained nonlinear MPC with online-learned dynamics unresolved.

Unconstrained LTV MPC dynamic regret, local nonlinear MPC cost bounds that assume recursive feasibility and clairvoyant terminal proximity, offline noisy linear Willems-lemma stability results without online dynamic regret, and unconstrained nonstochastic linear control do not unify recursive feasibility and tight dynamic regret for constrained nonlinear MPC.

## Source

Yiheng Lin, Yang Hu, Guannan Qu, Tongxin Li, Adam Wierman · [Bounded-Regret MPC via Perturbation Analysis: Prediction Error, Constraints, and Nonlinearity](<https://arxiv.org/pdf/2210.12312v1#page=10>) · NeurIPS 2022 · arXiv 2210.12312v1 · Section 1, p. 2, and Section 5, Theorem 5.1 and Limitations, pp. 9–10, p. 10.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-841) · [All questions](../../../README.md)
