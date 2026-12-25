# Can value-based deep RL compute–data–UTD power laws and optimal weight-reset and decay schedules be derived from first principles?

FRL-794 · Revision 1 · Open question · Adapted from the formulation of 6 Feb 2025 · [FrontierRL](https://frontierrltheory.com/questions/frl-794.html)

Optimization › First-principles value-based RL UTD and reset scaling laws · Off-policy value-based deep RL under compute–data–UTD resource budgets · Analytical Pareto frontier (D_J, C_J) and optimal (N, λ_wd, T_reset) schedules

Empirical scaling studies reveal predictable power-law Pareto frontiers relating data D_J(σ), compute C_J(σ), batch size B*(σ), and learning rate η*(σ) as functions of the updates-to-data ratio σ in off-policy value-based RL. Whether these laws follow from first-principles TD stochastic approximation and plasticity theory—and how model size, weight decay, and reset frequency scale optimally with σ—remains open.

## Formulation

Consider off-policy value-based deep RL trained by TD updates with updates-to-data ratio σ, batch size B, learning rate η, parameter count N, weight decay λ_wd, and periodic reset period T_reset under combined resource budget F_0 = C + δ D. Empirically, reaching return J follows power laws D_J(σ) ≈ D_J^{min} + (β_J / σ)^{α_J}, C_J(σ) ≈ 10 N B*(σ) σ D_J(σ), B*(σ) ≈ (β_B / σ)^{α_B}, and σ*(F_0) ≈ (β_σ / F_0)^{α_σ}, fitted at fixed N without weight resets or offline-to-online coupling.

$$
D_J(\sigma,N)=D_J^{\min}+(\beta_J/\sigma)^{\alpha_J},\quad\arg\max_{(B,\eta,\lambda_{\mathrm{wd}},T_{\mathrm{reset}},\sigma)}J\ \text{s.t.}\ C+\delta D\le F_0.
$$

Derive from first principles of bootstrapped TD stochastic approximation, replay overfitting, and plasticity degradation the exact compute–data–UTD Pareto frontier (D_J(σ, N), C_J(σ, N)) (determining whether power laws or refined functional forms are fundamental), and establish the optimal joint scaling laws for model size N, weight decay λ_wd*(σ), and weight-reset interval T_reset*(σ) as σ grows.

## What the evidence establishes

- **Szlak & Shamir · 8 Dec 2021** · [Sections 2–4, pp. 4–12, p. 5](<https://arxiv.org/pdf/2112.04213v1#page=5>) — Analyzes sample and update tradeoffs for tabular Q-learning with replay buffers without addressing deep nonlinear UTD scaling, plasticity loss, or parameter resets.
- **Nikishin et al. · 16 May 2022** · [Sections 3–5, pp. 3–8, p. 4](<https://arxiv.org/pdf/2205.07802v1#page=4>) — Identifies primacy bias at high replay ratios and introduces periodic parameter resets empirically without deriving optimal reset-frequency scaling laws.
- **Sokar et al. · 13 Jun 2023** · [Sections 4–5, pp. 5–8, p. 5](<https://arxiv.org/pdf/2302.12902v2#page=5>) — Documents how increasing replay ratio accelerates neuron dormancy in value networks, motivating plasticity controls without an analytical compute–data frontier.
- **Rybkin et al. · 25 Jul 2025** · [Section 3, p. 3, Eqs. 4.1–4.6, pp. 4–6, and Section 7, p. 9, p. 5](<https://arxiv.org/pdf/2502.04327v2#page=5>) — Establishes empirical power-law compute–data–UTD frontiers and optimal batch-size/learning-rate schedules, explicitly leaving theoretical grounding and weight-decay/reset-frequency dependence on σ open.

Supervised i.i.d. kernel scaling derivations lacking moving TD targets and endogenous policy shift, tabular replay update-count bounds, or purely empirical power-law curve fits at fixed model size without resets do not resolve the theoretical scaling law problem.

## Source

Oleh Rybkin, Michal Nauman, Preston Fu, Charlie Snell, Pieter Abbeel, Sergey Levine, Aviral Kumar · [Value-Based Deep RL Scales Predictably](<https://arxiv.org/pdf/2502.04327v2#page=9>) · ICML 2025 · arXiv 2502.04327v2 · Section 7, Items 1–2, p. 9, and Section 4, Eqs. 4.1–4.6, pp. 4–6.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-794) · [All questions](../../../README.md)
