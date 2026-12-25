# Can non-stationary MDPs with general function approximation achieve the sharp L^(1/3) variation-budget exponent without knowing local transition variations?

FRL-820 · Revision 1 · Open question · Adapted from the formulation of 1 Jun 2023 · [FrontierRL](https://frontierrltheory.com/questions/frl-820.html)

Exploration › Non-stationary MDPs with general function approximation · Episodic drifting-transition MDPs with bounded Dynamic Bellman Eluder dimension · Sharp L^(1/3) variation-budget exponent and unknown local variation adaptation

Under general value function approximation with bounded Dynamic Bellman Eluder (DBE) dimension, the sliding-window algorithm SW-OPEA attains dynamic regret scaling as K L^(1/4) (equivalently Δ_P^(1/4) K^(3/4)) and requires knowing local transition variation budgets inside its confidence bonuses. Tightening the exponent to the minimax L^(1/3) rate and removing prior variation knowledge remain open.

## Formulation

Consider an episodic non-stationary MDP (S, A, H, {P_h^k}, {r_h^k}) over K episodes with value function class F = F_1 × ⋯ × F_H satisfying realizability and generalized Bellman completeness T_h^k F_{h+1} ⊆ G_h. Let d_DBE = dim_DBE(F, D_Δ, ε) be the Dynamic Bellman Eluder dimension, Δ_P(K) and Δ_R(K) the total transition and reward variation budgets, and L = max_{h, t strictly less than k} (k − t)^(−1) Σ_{s=t}^{k−1} sup_{s',a} ‖P_h^(s+1)(·|s',a) − P_h^s(·|s',a)‖_1 the maximum average transition variation (with Δ_P(K) ≤ HKL).

$$
\mathrm{DReg}(K)=\widetilde{O}\!\Bigl(\mathrm{poly}(H)\sqrt{d_{\mathrm{DBE}}\log|\mathcal{G}|\cdot K}+\mathrm{poly}(H)(d_{\mathrm{DBE}}\log|\mathcal{G}|)^{1/3}\Delta_P^{1/3}K^{2/3}\Bigr)\quad(\text{unknown }\Delta_P^w).
$$

For non-stationary episodic MDPs with bounded Dynamic Bellman Eluder dimension d_DBE, does there exist an algorithm that simultaneously (1) sharpens the variation-budget dependence from SW-OPEA's K L^(1/4) (Δ_P^(1/4) K^(3/4)) to the minimax-optimal K L^(1/3) (Δ_P^(1/3) K^(2/3)) matching tabular and linear MDPs, and (2) operates parameter-free without knowing the local transition variation budget Δ_P^w(k, h) in advance?

## What the evidence establishes

- **Jin et al. · Dec 2021** · [Definition 7 and Theorem 15, pp. 4–7, p. 4](<https://proceedings.neurips.cc/paper_files/paper/2021/file/6f5e4e86a87220e5d361ad82f1ebc335-Paper.pdf#page=4>) — Introduces Bellman Eluder dimension and GOLF attaining Õ(H^2 √(d_BE K log|G|)) regret in stationary general-function-approximation MDPs.
- **Wei & Luo · 5 Sept 2021** · [Table 1, p. 2, and Section 3, p. 5, p. 5](<https://arxiv.org/pdf/2102.05406v3#page=5>) — Achieves parameter-free Δ^(1/3) K^(2/3) dynamic regret for tabular and linear MDPs via MASTER, establishing the target exponent for general function approximation.
- **Foster et al. · 12 Aug 2023** · [Section 2–3, pp. 4–8, p. 6](<https://arxiv.org/pdf/2211.14250v2#page=6>) — Extends Decision-Estimation Coefficient complexity to model-free and adversarial interactive decision making for static regret, without covering dynamic regret under drifting transitions.
- **Feng et al. · 1 Jun 2023** · [Section 4, p. 8, Theorems 5.2 and 5.6, Corollaries 5.3 and 5.7, pp. 9–14, and Section 6, p. 14, p. 14](<https://arxiv.org/pdf/2306.00861v1#page=14>) — Introduces Dynamic Bellman Eluder dimension and SW-OPEA achieving K L^(1/4) dynamic regret with known local variation budgets, explicitly leaving both the L^(1/4) to L^(1/3) tightening and unknown-variation adaptation open.

Stationary general-function-approximation bounds (GOLF), static-regret adversarial DEC bounds, tabular or linear-MDP dynamic regret rates, or sliding-window bounds that require knowing local transition variation Δ_P^w(k, h) do not settle parameter-free L^(1/3) dynamic regret under general function approximation.

## Source

Songtao Feng, Ming Yin, Ruiquan Huang, Yu-Xiang Wang, Jing Yang, Yingbin Liang · [Non-stationary Reinforcement Learning under General Function Approximation](<https://arxiv.org/pdf/2306.00861v1#page=14>) · ICML 2023 · arXiv 2306.00861v1 · Section 4, p. 8, Theorem 5.2 and Corollary 5.3, pp. 9–10, and Section 6, p. 14.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-820) · [All questions](../../../README.md)
