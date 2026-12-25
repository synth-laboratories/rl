# What is the sharp minimax sample complexity of online interactive KL, χ2, and Wasserstein distributionally robust MDPs without vanishing-minimal-value, generative-model, or small-radius assumptions?

FRL-718 · Revision 1 · Open question · Adapted from the formulation of 4 Apr 2024 · [FrontierRL](https://frontierrltheory.com/questions/frl-718.html)

Exploration › Distributionally robust reinforcement learning · Online episodic and average-reward DR-MDPs without a generative model · Minimax sample complexity and regret

Without a generative model, interactive distributionally robust RL suffers exponential hardness in general due to support shift, with tight online bounds known only for TV balls under vanishing minimal value. Characterizing sharp online complexity for KL, χ2, and Wasserstein balls—and general-radius online average-reward DR-MDPs—remains open.

## Formulation

Let M_0 = (S, A, P^0, r) be an unknown finite nominal MDP (episodic horizon H or infinite-horizon average-reward) with (s, a)-rectangular divergence ball U_ρ(P^0) = ∏_{(s,a)} {P_{s,a} in Δ(S) : D(P_{s,a} ‖ P^0_{s,a}) ≤ ρ} for D in {KL, χ^2, TV, W_1}. The learner interacts online solely with the nominal MDP P^0 (no generative oracle) to find an ε-optimal policy maximizing inf_{P in U_ρ(P^0)} V_P^π.

$$
V^{\pi,\rho}:=\inf_{P\in\mathcal{U}_{\rho}(P^0)} V_P^{\pi},\qquad K^*(S,A,H,\rho,\varepsilon)\ \text{for }D\in\{\mathrm{KL},\chi^2,W_1\}\text{ and online DR-AMDP}.
$$

Without a generative model or vanishing-minimal-value assumption, what exact structural complexity parameter governs polynomial online sample complexity for KL, χ2, and Wasserstein-W1 episodic DR-MDPs, and what is the tight minimax dependence on (S, A, H, ρ, ε)? For average-reward DR-MDPs with arbitrary radius ρ and single-trajectory online interaction (beyond uniform ergodicity and small-radius restrictions), what is the sharp minimax sample complexity or regret?

## What the evidence establishes

- **Shi & Chi · 11 Aug 2022** · [Section 4, Theorems 1–2, pp. 10–11, and Section 6, p. 16, p. 10](<https://arxiv.org/pdf/2208.05767v1#page=10>) — Establishes near-optimal offline sample complexity for KL-regularized distributionally robust MDPs under robust single-policy concentrability.
- **Shi et al. · 26 May 2023** · [Section 1.1, p. 3, and Section 4, Theorems 1–4, pp. 9–12, p. 10](<https://arxiv.org/pdf/2305.16589v1#page=10>) — Pins down sharp minimax sample complexity for TV and χ2 discounted DR-MDPs given a generative model, showing how robustness alters effective horizon scaling.
- **Liu & Xu · 23 Feb 2024** · [Section 1, p. 2, Theorem 5.1, p. 6, and Sections 6–7, pp. 8–9, p. 8](<https://arxiv.org/pdf/2402.15399v1#page=8>) — Analyzes online off-dynamics linear DR-MDPs under TV balls, leaving open whether an extra √d factor can be removed to match standard linear MDPs.
- **Lu et al. · 4 Apr 2024** · [Section 1, p. 4, Section 4, p. 15, and Section 5, p. 18, p. 18](<https://arxiv.org/pdf/2404.03578v1#page=18>) — Proves linear regret hardness in general interactive DR-RL via support shift, solves TV balls under vanishing minimal value, and leaves interactive KL and χ2 DR-MDPs open.
- **Chen et al. · 15 May 2025** · [Section 1, p. 3, Theorem 4.5, p. 9, and Section 6, p. 11, p. 11](<https://arxiv.org/pdf/2505.10007v1#page=11>) — Obtains the first finite-sample Õ(S A t_mix^2 ε^(−2)) bound for average-reward DR-MDPs under a generative model, uniform ergodicity, and small radius, leaving general-radius and online settings open.
- **Satheesh et al. · 11 Feb 2026** · [Section 7, Theorem 7.1 & Corollary 7.2, p. 8, and Appendix, p. 30, p. 30](<https://arxiv.org/pdf/2602.11387v1#page=30>) — Derives polynomial sample complexity for s- and non-rectangular discounted and average-reward RMDPs with general parameterization, leaving sharp information-theoretic lower bounds open.

Generative-model or offline-dataset bounds, TV-ball online algorithms relying on vanishing minimal value, or small-radius uniformly ergodic average-reward bounds with a simulator do not resolve interactive online DR-RL.

## Source

Miao Lu, Han Zhong, Tong Zhang, Jose Blanchet · [Distributionally Robust Reinforcement Learning with Interactive Data Collection: Fundamental Hardness and Near-Optimal Algorithm](<https://arxiv.org/pdf/2404.03578v1#page=18>) · arXiv 2404.03578v1 · Section 1, p. 4, Section 4, p. 15, and Section 5, p. 18.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-718) · [All questions](../../../README.md)
