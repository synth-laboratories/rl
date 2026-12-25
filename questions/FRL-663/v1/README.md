# What is the exact minimax regret-inference Pareto frontier for multi-arm (K ≥ 3) and contextual adaptive experimental design?

FRL-663 · Revision 1 · Open question · Adapted from the formulation of Apr 2023 · [FrontierRL](https://frontierrltheory.com/questions/frl-663.html)

Learning theory › Adaptive experimental design · Multi-arm and contextual trials · Regret-inference Pareto frontier

For two-arm uncontextual adaptive experiments, Simchi-Levi and Wang proved the sharp minimax Pareto law R_T · e_T = Θ(1) trading off expected regret against treatment-effect estimation error. Extending this exact Pareto frontier to K ≥ 3 arms and d-dimensional contextual linear adaptive experiments remains open.

## Formulation

In an adaptive experiment over T rounds with K ≥ 3 treatments (or contextual linear means μ_a(x) = ⟨θ_a, x⟩ for x_t in R^d) and sub-Gaussian noise, an experimental design (π, Δ̂_T) specifies an adaptive assignment policy π and a terminal estimator Δ̂_T of the treatment-effect vector Δ(μ) = (μ_k − μ_1)_{k=2}^K (or conditional treatment effect τ(x)). Evaluate worst-case expected regret R_T(π) = sup_μ E_μ^π[∑_{t=1}^T (max_k μ_k − μ_{A_t})] jointly with statistical estimation error e_T(π, Δ̂_T) = sup_μ E_μ^π[||Δ̂_T − Δ(μ)||_2²] (or l_∞ error).

$$
R_T(\pi)\cdot e_T(\pi, \widehat{\Delta}_T) = \Theta\bigl(\Phi(K, d)\bigr)\qquad \text{for } K \ge 3\ \text{and contextual } x_t \in \mathbb{R}^d.
$$

Characterize the exact joint (K, T) and (d, K, T) minimax Pareto frontier relating expected regret R_T(π) and treatment-effect estimation MSE e_T(π, Δ̂_T) for multi-arm (K ≥ 3) and contextual linear adaptive experiments, and determine whether a single Pareto-optimal design simultaneously supports valid asymptotically normal anytime confidence intervals.

## What the evidence establishes

- **Simchi-Levi & Wang · Apr 2023** · [Section 1, p. 2, and Section 6, p. 9, p. 2](<https://proceedings.mlr.press/v206/simchi-levi23a/simchi-levi23a.pdf#page=2>) — Establishes the exact minimax R_T · e_T = Θ(1) regret-inference Pareto frontier for two-arm adaptive experiments while leaving multi-arm and contextual Pareto optimality open.
- **Han et al. · 9 Dec 2024** · [Theorem 4.2 and Corollary 4.3, p. 13, p. 13](<https://arxiv.org/pdf/2412.06126v1#page=13>) — Derives precise arm-pull dynamics and normal-approximation coverage errors for UCB in multi-armed bandits without resolving the general minimax regret-inference frontier.
- **Han · 29 Jan 2026** · [Theorem 2.7 and Corollary 2.9, pp. 10–11, p. 10](<https://arxiv.org/pdf/2601.21131v1#page=10>) — Characterizes arm-pull stability and adaptive inference for Thompson sampling while noting general finite-horizon stability notions remain open.

The two-arm uncontextual case (K = 2) with fixed gap scale is already characterized at R_T · e_T = Θ(1). Studies of arm-pull stability for specific algorithms such as UCB or Thompson sampling do not establish the general minimax Pareto frontier.

## Source

David Simchi-Levi, Chonghuan Wang · [Multi-armed Bandit Experimental Design: Online Decision-making and Adaptive Inference](<https://proceedings.mlr.press/v206/simchi-levi23a/simchi-levi23a.pdf#page=2>) · AISTATS 2023 · PMLR 206 · Section 1, p. 2, and Section 6, p. 9.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-663) · [All questions](../../../README.md)
