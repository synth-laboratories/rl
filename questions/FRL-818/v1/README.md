# Can a state-space-free poly(d, H, A, K)-time algorithm attain minimax-optimal dynamic regret in adversarial linear mixture MDPs with unknown transitions?

FRL-818 · Revision 1 · Open question · Adapted from the formulation of 5 Nov 2024 · [FrontierRL](https://frontierrltheory.com/questions/frl-818.html)

Exploration › Computationally efficient linear-mixture dynamic regret · Episodic adversarial linear mixture MDPs with unknown transitions · |S|-free poly(d, H, A, K)-time minimax dynamic regret without knowing P̄_K

In episodic adversarial linear mixture MDPs with unknown transitions, the hybrid occupancy-measure algorithm OOPE matches the exact minimax dynamic regret Θ(d √(H^3 K) + √(HK(H + P̄_K))) without knowing comparator path length P̄_K, yet computes OMD projections over |S|^2 A occupancy coordinates. Achieving this rate in poly(d, H, A, K) time independent of |S| remains open.

## Formulation

Consider an inhomogeneous episodic B-bounded linear mixture MDP (S, A, H, {P_h}, {r_{k,h}}) with unknown transition parameters θ_h* in ℝ^d satisfying P_h(s' | s, a) = φ(s' | s, a)^T θ_h*, ‖θ_h*‖_2 ≤ B, and adversarial rewards r_{k,h} in [0, 1] under full-information (or bandit) feedback. Against any comparator policy sequence π_{1:K}^c with visitation-weighted path length P̄_K = Σ_{k=2}^K Σ_{h=1}^H E_{s ~ q_{k,h}^{P, π_k^c}}[‖π_{k,h}^c(·|s) − π_{k−1,h}^c(·|s)‖_1], dynamic regret is D-Reg_K(π_{1:K}^c) = Σ_{k=1}^K (V_{k,1}^{π_k^c}(s_{k,1}) − V_{k,1}^{π_k}(s_{k,1})).

$$
\mathrm{DReg}_K(\pi_{1:K}^c)=\widetilde{O}\!\Bigl(d\sqrt{H^3 K}+\sqrt{HK(H+\bar{P}_K)}\Bigr)\quad\text{in }\mathrm{poly}(d,H,A,K)\text{-time (}|S|\text{-free)}.
$$

Does there exist a computationally efficient, |S|-free poly(d, H, A, K)-time algorithm (such as a pure policy-optimization method) that attains the minimax-optimal dynamic regret Õ(d √(H^3 K) + √(HK(H + P̄_K))) without prior knowledge of P̄_K in adversarial linear mixture MDPs with unknown transitions—and what is the tight computationally efficient rate under bandit feedback?

## What the evidence establishes

- **Ji et al. · 15 May 2023** · [Section 1, pp. 1–3, and Section 4, p. 3](<https://arxiv.org/pdf/2305.08359v1#page=3>) — Combines occupancy-measure OMD with variance-aware value-targeted regression for horizon-free static regret in adversarial linear mixture MDPs, inheriting poly(|S|) computation from occupancy projections.
- **Liu et al. · 17 Oct 2023** · [Section 1, Table 1, pp. 2–3, p. 3](<https://arxiv.org/pdf/2310.11550v1#page=3>) — Develops policy-optimization techniques for adversarial linear MDPs under bandit feedback without matching unknown-path-length dynamic regret in unknown-transition linear mixture MDPs.
- **Li et al. · 5 Nov 2024** · [Table 1, p. 2, Section 1, p. 3, Section 4.2.1, p. 8, and Theorems 1–2 and Section 6, p. 10, p. 10](<https://arxiv.org/pdf/2411.03107v1#page=10>) — Proves minimax-optimal Õ(d √(H^3 K) + √(HK(H + P̄_K))) dynamic regret without knowing P̄_K via OOPE using Dykstra projections in poly(|S|) time, explicitly posing |S|-free poly(d, H, A, K)-time attainment as the chief open question.

Occupancy-measure algorithms requiring poly(|S|) runtime via Dykstra or LP projections over S × A × S polytopes, static-regret bounds, or policy-optimization bounds that assume known path length P_K or lose horizon/switching factors do not settle |S|-free minimax dynamic regret.

## Source

Long-Fei Li, Peng Zhao, Zhi-Hua Zhou · [Near-Optimal Dynamic Regret for Adversarial Linear Mixture MDPs](<https://arxiv.org/pdf/2411.03107v1#page=10>) · NeurIPS 2024 · arXiv 2411.03107v1 · Table 1, p. 2, Section 1, p. 3, Section 4.2.1, p. 8, and Theorems 1–2 and Section 6, p. 10.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-818) · [All questions](../../../README.md)
