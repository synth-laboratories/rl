# What is the minimax horizon–group-size–staleness frontier for synchronous and asynchronous GRPO under trajectory versus token importance correction and finite-G normalization bias?

FRL-826 · Revision 1 · Open question · Adapted from the formulation of 4 Aug 2025 · [FrontierRL](https://frontierrltheory.com/questions/frl-826.html)

Optimization › Synchronous and asynchronous GRPO scaling frontiers · Critic-free group-relative RLVR with trajectory, sequence, and stale rollouts · Minimax (T, G, B, τ) rates, GSPO vs TIC-GRPO trade-off, and finite-G bias

Trajectory-level importance correction (TIC-GRPO) improves synchronous GRPO stationarity bounds by √T over token-level GRPO, while group-mass capping (GMC-GRPO) achieves an N^(−4/5) G^(−2/5) τ_4^(1/5) asynchronous staleness rate. Yet minimax optimization lower bounds in (T, G, B, τ), sharp GSPO versus TIC-GRPO bias–variance comparisons, and global convergence of clipped finite-G KL-free GRPO remain open.

## Formulation

For prompt x ~ p, GRPO draws a group of G ≥ 2 responses y^(1), …, y^(G) ~ π_{θ_old}(·|x) of horizon up to T with verifiable rewards r_i in [0, R], computes group-relative advantages A_i = (r_i − r̄_G)/(σ̂_G + ε_std), and performs K updates using token ratios ρ_{i,t}(θ), full-trajectory ratios ρ_i(θ) = ∏_t ρ_{i,t}(θ) (TIC-GRPO), geometric length-normalized ratios ρ_i(θ)^(1/|y^(i)|) (GSPO), or group-mass-capped ratios ρ_i(θ)/max{1, ρ̄_G/(1 + ε)} (GMC-GRPO) under asynchronous rollout delay τ_n with fourth moment τ_4.

$$
\min_{\mathrm{GRPO}}\frac{1}{NK}\sum_{n,k}\mathbb{E}\|\nabla J(\theta_{n,k})\|^2\asymp\Theta\!\Bigl(\frac{T^\alpha}{N}+T^\beta\sqrt{\frac{B^{-1}+G^{-1}}{N}}+\Bigl(\frac{\tau_4}{G^2\varepsilon^2 N^4}\Bigr)^\gamma\Bigr).
$$

Under a fixed rollout budget M = NBG, what are the minimax-optimal exponents in horizon T, batch size B, group size G, and asynchronous delay τ_4 for critic-free group-relative RLVR (including non-ratio weighting rules)? How does length-geometric sequence weighting (GSPO) trade bias against variance relative to unbiased trajectory weighting (TIC-GRPO), and how do finite-G standard-deviation whitening, ratio clipping, and zero KL regularization (β_KL = 0) alter GRPO's fixed points and global convergence rate?

## What the evidence establishes

- **Vojnovic & Yun · 13 Mar 2025** · [Section 2.3, pp. 10–11, p. 10](<https://arxiv.org/pdf/2502.18548v3#page=10>) — Derives exact GRPO stationary fixed-point equations in the unclipped G = 2 and G → ∞ limits, revealing non-logarithmic preference pooling and an effective policy-dependent KL weight β σ(π_θ).
- **Mroueh · 20 Oct 2025** · [Sections 2–5, pp. 2–11, p. 6](<https://arxiv.org/pdf/2503.06639v4#page=6>) — Proves that unclipped KL-regularized GRPO induces an adaptive weighted contrastive loss with monotonic success-probability amplification, without covering clipping, finite-G bias, or β_KL = 0.
- **Zheng et al. · 28 Jul 2025** · [Section 2–3, pp. 2–4, p. 3](<https://arxiv.org/pdf/2507.18071v2#page=3>) — Introduces length-geometric sequence importance ratios (GSPO) to stabilize long-horizon and MoE training empirically, without a sharp bias–variance convergence comparison against full-trajectory ratios.
- **Pang et al. · 1 Nov 2026** · [Theorems 5.1–5.2 and Sections 5.1–5.2, pp. 9–10, p. 9](<https://arxiv.org/pdf/2508.02833v8#page=9>) — Proves O(T/N + T √((B^(−1) + G^(−1))/N)) stationarity for TIC-GRPO versus T^(3/2) for token-level GRPO2 and exposes original GRPO's unattenuated length-variance bias, noting the lack of minimax optimization lower bounds and std-whitening analysis.
- **He et al. · 1 Oct 2026** · [Theorem 1 and Corollary 2, pp. 6–7, and Section 6, p. 9, p. 9](<https://arxiv.org/pdf/2610.01896v1#page=9>) — Proves asynchronous GMC-GRPO converges with staleness rate (τ_4 / (G^2 ε^2 N^4))^(1/5) under local overlap, explicitly leaving optimal delay-tolerant weighting rules beyond ratio estimators and minimax staleness lower bounds open.

Unclipped KL-regularized G = 2 or G → ∞ fixed-point derivations, variance-order-only comparisons without optimization lower bounds, or local-overlap ratio-only asynchronous upper bounds do not establish the sharp minimax (T, G, B, τ) frontier or clipped KL-free global convergence of GRPO.

## Source

Lei Pang, Jun Luo, Ruinan Jin · [TIC-GRPO: Provable and Efficient Optimization for Reinforcement Learning from Human Feedback](<https://arxiv.org/pdf/2508.02833v8#page=9>) · NeurIPS 2026 · arXiv 2508.02833v8 · Theorems 5.1–5.2 and Sections 5.1–5.2, pp. 9–10.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-826) · [All questions](../../../README.md)
