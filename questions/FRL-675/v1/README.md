# What is the exact cost-aware and finite-sample minimax complexity of active sequential hypothesis testing?

FRL-675 · Revision 1 · Open question · Adapted from the formulation of 20 Mar 2012 · [FrontierRL](https://frontierrltheory.com/questions/frl-675.html)

Exploration › Active sensing · Sequential hypothesis testing · Cost-aware and finite-sample complexity

Classical active sequential hypothesis testing characterizes the leading log(1/δ)/D^*(h) stopping time under unit action costs as error vanishes. Exact optimal expected cost under random action-dependent costs and tight finite-sample non-asymptotic bounds under dynamic hypothesis elimination remain open.

## Formulation

An active decision maker seeks to identify an unknown true hypothesis h^* in H = {1, …, M} by sequentially choosing actions a_t in A (|A| = K), observing Y_t ~ P_{h^*, a_t}, and incurring a positive random action cost C_t ~ Q_{h^*, a_t} (with optional cancellation or unit costs C_t = 1). The agent stops at an adapted stopping time τ and outputs ĥ_τ in H subject to fixed-confidence error max_{h in H} Pr_h[ĥ_τ ≠ h] ≤ δ.

$$
\inf_{\pi,\tau:\,\max_h \Pr_h[\widehat{h}_\tau\neq h]\le\delta}\mathbb{E}_h\!\left[\sum_{t=1}^{\tau} C_t\right]\quad \text{and}\quad \mathbb{E}_h[\tau]\text{ for finite }\delta\in(0,1/2).
$$

First, for random action-dependent costs C_t (including cost-observation and cancellation models), establish the exact fundamental lower bound and an asymptotically optimal adaptive sensing policy for total expected cost. Second, for finite target error δ in (0, 1/2) and large (M, K), characterize tight matching non-asymptotic lower and upper bounds on expected stopping time under dynamic hypothesis elimination.

## What the evidence establishes

- **Naghshvar & Javidi · 20 Mar 2012** · [Section III, p. 9, and Section V, pp. 14–15, p. 14](<https://arxiv.org/pdf/1203.4626v1#page=14>) — Establishes asymptotic optimality of Extrinsic Jensen–Shannon policies for unit-cost active sequential hypothesis testing while noting non-asymptotic lower-bound looseness and generalizations as future work.
- **Vershinin et al. · 22 Dec 2025** · [Abstract, p. 1, and Theorem 1, p. 4, p. 4](<https://arxiv.org/pdf/2512.19067v1#page=4>) — Analyzes cost-aware active sequential hypothesis testing with positive random action costs and action cancellation, deriving expected-count scaling while leaving exact minimax cost optimality open.
- **Lin et al. · 1 May 2026** · [Theorem 1, p. 6, and Section V, Future work, p. 8, p. 6](<https://arxiv.org/pdf/2605.01039v1#page=6>) — Derives finite-sample δ-PAC stopping-time bounds for elimination-augmented Track-and-Stop, leaving separated elimination-versus-stopping thresholds and tight non-asymptotic lower bounds open.

First-order δ → 0 asymptotics for deterministic unit-cost actions and fixed-budget error-exponent formulations do not settle random action costs or non-asymptotic finite-δ scaling in (M, K, log(1/δ)).

## Source

Mohammad Naghshvar, Tara Javidi · [Active sequential hypothesis testing](<https://arxiv.org/pdf/1203.4626v1#page=14>) · arXiv 1203.4626v1 · Section III, p. 9, and Section V, Discussion and Future Work, pp. 14–15.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-675) · [All questions](../../../README.md)
