# What is the optimal dimension-dependent regret–query frontier for safe learning under irreversible multichain dynamics, and does sublinear counterfactual regret survive without an exact OOD oracle?

FRL-776 · Revision 1 · Open question · Adapted from the formulation of 19 Feb 2025 · [FrontierRL](https://frontierrltheory.com/questions/frl-776.html)

Exploration › Regret–query frontier under irreversible multichain dynamics · Reset-free infinite-state multichain MDPs with absorbing traps and mentor queries · Optimal (T, n) counterfactual regret–query exponent and OOD-oracle-free safety

In infinite-state multichain MDPs with absorbing catastrophic traps and no resets, asking a mentor for help via an exact ε-ball out-of-distribution detector yields Õ(T^((2n+1)/(2n+2))) counterfactual regret and mentor queries. Whether this curse-of-dimensionality exponent is optimal—and whether sublinear counterfactual regret survives without an exact OOD distance oracle or infallible mentor—remains open.

## Formulation

Consider a reset-free infinite-state multichain MDP with metric state space S ⊂ ℝ^n, finite actions A, unknown transition kernel P, reward r in [0, 1], and absorbing catastrophic traps. Over T steps, the learner has a policy class Π of VC dimension d containing a mentor policy π^m and may query π^m at step t (q_t in {0, 1}). Under σ-smooth visitation distributions (P, D_1, π^m) in V(σ) and L-local transition generalization (P, π^m) in P(L), algorithm Γ_final uses an exact ε-ball OOD detector to attain both counterfactual regret Reg_MDP(T) = E[Σ_{t=1}^T r(s_t^m, π^m(s_t^m)) − r(s_t, a_t)] and mentor queries Q(T) = E[Σ_{t=1}^T q_t] bounded by Õ(T^((2n+1)/(2n+2))).

$$
\inf_{\Gamma}\max\bigl\{\mathrm{Reg}_{\mathrm{MDP}}(T),\,Q(T)\bigr\}\ \text{vs.}\ \widetilde{O}\bigl(T^{\frac{2n+1}{2n+2}}\bigr)\quad\text{in }(T,n,d,\sigma,L)\text{ without exact OOD oracle.}
$$

Determine the minimax Pareto frontier of counterfactual regret Reg_MDP(T) and mentor queries Q(T) in (T, n, d, σ, L) under irreversible multichain dynamics—whether the (2n+1)/(2n+2) exponent can be strictly improved via sharper analysis, intrinsic dimension, or offline warm-start data—and whether o(T) counterfactual regret and queries remain attainable with imperfect OOD detectors or non-fatal warning signals rather than an exact metric OOD oracle.

## What the evidence establishes

- **Plaut et al. · 11 Sept 2026** · [Theorem 10 and Corollary 11, pp. 16–17, and Section 7, pp. 18–19, p. 18](<https://arxiv.org/pdf/2502.14043v4#page=18>) — Proves the first Õ(T^((2n+1)/(2n+2))) counterfactual regret and query bounds for infinite-state irreversible multichain MDPs, explicitly posing the dimension exponent, cover computation, imperfect OOD detection, and mentor-free cautious learning as open.
- **Cohen & Hutter · 15 Jun 2020** · [Section 4, Corollary 6, p. 8, p. 8](<https://arxiv.org/pdf/2006.08753v1#page=8>) — Establishes Bayesian safety and asymptotic post-error optimality using mentor queries without counterfactual no-regret bounds against the mentor trajectory.
- **Nguyen & Cheng · 22 Jul 2023** · [Theorem 5.3, p. 8, p. 8](<https://arxiv.org/pdf/2301.02389v3#page=8>) — Achieves Õ((B + 1)√(d^3 H^4 K)) regret and external resets in linear MDPs, relying on external reset interventions after entering traps rather than preventing irreversible catastrophe.
- **Fatemi et al. · Jun 2019** · [Sections 3–4, pp. 3–6, p. 5](<https://proceedings.mlr.press/v97/fatemi19a/fatemi19a.pdf#page=5>) — Formalizes dead-end states and secure exploration value bounds in tabular MDPs without counterfactual online regret guarantees in continuous irreversible multichain spaces.

Without any mentor, prior knowledge, or recoverability, absorbing trap instances force Ω(T) regret. Communicating or reset-assisted continuous-state regret bounds, episodic imitation learning with resets, or post-mistake asymptotic guarantees do not resolve the irreversible multichain counterfactual regret–query frontier.

## Source

Benjamin Plaut, Juan Liévano-Karim, Hanlin Zhu, Stuart Russell · [Safe Learning Under Irreversible Dynamics via Asking for Help](<https://arxiv.org/pdf/2502.14043v4#page=18>) · JMLR 2026 · arXiv 2502.14043v4 · Section 6.2, Theorem 10 and Corollary 11, pp. 16–17, and Section 7, pp. 18–19.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-776) · [All questions](../../../README.md)
