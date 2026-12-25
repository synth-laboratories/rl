# What is the exact rate-distortion curve D_e(B) for B-bit finite-memory control in general discounted POMDPs beyond contractive filters?

FRL-787 · Revision 1 · Open question · Adapted from the formulation of 2 Nov 2026 · [FrontierRL](https://frontierrltheory.com/questions/frl-787.html)

Partial observability › Finite-memory POMDP rate-distortion control · Discounted finite POMDPs with B-bit finite-state controllers beyond contractive filters · Tight value-loss curve D_e(B) matching decision-witness converse without γ Λ_δ below 1

Decision-witness Fano bounds establish a general information-theoretic converse on the value loss D_e(B) of any B-bit finite-state controller in a discounted POMDP, while predictive quantization via RECAP gives a constructive upper bound only under a contractive regularized Bayes filter condition γ Λ_δ strictly below 1. The tight decay law of D_e(B) and matching non-contractive constructions remain open.

## Formulation

Consider a discounted finite POMDP e = (P_e, O_e, r_e, ξ_e, γ) with optimal full-history value V_e*, belief states b_t in Δ(S), and the class Π_B of B-bit finite-state controllers κ = (Z, ν_0, {π_t}, {φ_t}) with |Z| ≤ 2^B, memory transitions Z_{t+1} ~ φ_t(· | Z_t, Y_t, A_t), and actions A_t ~ π_t(· | Z_t, Y_t). Define the B-bit rate-distortion value gap D_e(B) := V_e* − sup_{κ in Π_B} V_e^κ. A decision witness (ψ, Y_0, a*, η) partitions beliefs into N classes Θ_t = ψ(b_t) with Bellman action margin η on event E_t = {Θ_t in [N], Y_t in Y_0}.

$$
D_e(B):=V_e^*-\sup_{\kappa\in\Pi_B}V_e^{\kappa}\ge\sup_{(\psi,\mathcal{Y}_0,a^*,\eta)}\inf_{\kappa\in\Pi_B}\sum_{t\ge 0}\gamma^t\eta\,\mathbb{P}_e^{\kappa}(E_t)\Bigl(\frac{H(\Theta_t\mid Y_t,E_t)-I(\Theta_t;\tilde{Z}_t\mid Y_t,E_t)-1}{\log_2 N}\Bigr)_+.
$$

Trace the tight rate-distortion decay law D_e(B) as a function of memory budget B for general discounted POMDPs, and construct a predictive-quantization or recurrent-summary controller whose achievable value loss matches the decision-witness information-theoretic converse without requiring the contractive filter-stability assumption γ Λ_δ strictly below 1.

## What the evidence establishes

- **Subramanian et al. · 3 Sept 2021** · [Theorems 9 and 27, pp. 18–26, p. 21](<https://arxiv.org/pdf/2010.08843v2#page=21>) — Derives value-loss upper bounds for approximate information states via predictive sufficiency errors (ε, δ), without a matching bit-budget converse or non-contractive tightness guarantee.
- **Demirci et al. · 30 Jul 2024** · [Sections 2–4, pp. 4–14, p. 4](<https://arxiv.org/pdf/2312.14111v3#page=4>) — Establishes finite-memory belief approximation and contraction rates under filter stability for POMDPs, leaving non-mixing regimes without belief contraction open.
- **Kim · 13 Dec 2026** · [Theorems 1–3, pp. 2–4, p. 3](<https://arxiv.org/pdf/2601.03132v2#page=3>) — Bounds closed-loop cost gaps by Wasserstein belief error for restarted finite-memory filters and shows window truncation can destabilize optimal controllers when filter forgetting is slow.
- **Kutay et al. · 2 Nov 2026** · [Theorem 1, p. 4, Proposition 1, p. 5, Theorem 2, p. 7, and Section 6, p. 10, p. 7](<https://arxiv.org/pdf/2611.03414v1#page=7>) — Proves the decision-witness converse and tight beacon–odometry case, establishes RECAP's upper bound under γ Λ_δ strictly below 1, and explicitly poses tracing the full rate-distortion curve D_e(B) as open.

Action-independent noiseless beacon–odometry cycles (Proposition 1), window-length bounds requiring exponential Dobrushin filter contraction, or predictive-sufficiency upper bounds without bit-budget converses do not resolve general controlled or non-contractive POMDPs where γ Λ_δ ≥ 1 and RECAP's bound diverges.

## Source

Emrecan Kutay, Atilla Eryilmaz, Ness Shroff · [Finite-Memory Control of POMDPs: Fundamental Limits and Efficient Design](<https://arxiv.org/pdf/2611.03414v1#page=10>) · arXiv 2611.03414v1 · Section 6, p. 10, Theorem 1, p. 4, and Theorem 2, p. 7.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-787) · [All questions](../../../README.md)
