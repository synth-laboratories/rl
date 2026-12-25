# What coupled phase-transition threshold separates stable learning from collapse in label-free majority-voting Test-Time RL, and how can adaptive TTRL be certified anytime?

FRL-804 · Revision 1 · Open question · Adapted from the formulation of 9 Mar 2026 · [FrontierRL](https://frontierrltheory.com/questions/frl-804.html)

Optimization › Convergence-versus-collapse phase transition in majority-vote TTRL · Shared-parameter label-free majority-voting Test-Time RL on unlabeled prompt sets · Critical prompt-set size M_crit, collapse step T_collapse and anytime adaptive certificate

Single-step and per-prompt decoupled analyses of majority-vote Test-Time Reinforcement Learning predict irreducible population-majority bias and geometric sharpening toward frozen initial modes—contradicting empirical discoveries of positive out-of-distribution transfer from 100% wrong-mode prompts and a sharp prompt-count phase transition separating stable TTRL from rise-and-collapse. A coupled multi-prompt theory and adaptive stopping certificates remain open.

## Formulation

On an unlabeled prompt set D_test = {x_1, ..., x_M} with shared policy parameters θ_k in Θ, each iteration k samples N rollouts per prompt in batch B_k, computes the empirical majority answer a_{N, k}(x), and applies KL-regularized RL (GRPO, PPO, or online DPO) with self-reward 1{ans(y) = a_{N, k}(x)} and KL weight β. Let α_k be the population-majority error rate and Δ_k(x) the mode margin. Static single-step risk decomposes as R(f) ≤ R̂ + α_b + (K − 1) e^{−N γ^2 / 2} + G_N, and decoupled frozen-mode multi-step tilting obeys 1 − p_{maj}^{(k)} = O(e^{−k/β}), failing to capture cross-prompt parameter coupling K_θ.

$$
\theta_{k+1}=\mathcal{T}(\theta_k;\mathcal{B}_k,N,\beta,M)\implies\Phi_{\mathrm{crit}}(\alpha_0,\{\Delta_0(x)\},M,N,\beta,\mathcal{K}_{\theta}):\ M\le M_{\mathrm{crit}}\text{ vs. }T_{\mathrm{collapse}}<\infty.
$$

Analyze the coupled multi-prompt stochastic dynamical system of shared-parameter majority-voting TTRL to establish: (1) necessary and sufficient conditions under feature-coupling kernel K_θ for positive OOD transfer even from wrong-mode prompts; (2) the sharp phase-transition threshold Φ_crit determining critical dataset size M_crit and collapse time T_collapse; and (3) anytime-valid sequential stopping certificates τ_stop valid for correlated, adaptive TTRL trajectories halting before collapse.

## What the evidence establishes

- **Yang et al. · 22 Aug 2025** · [Sections 3–4, pp. 4–8, p. 5](<https://arxiv.org/pdf/2508.16456v1#page=5>) — Models multi-round LLM self-correction probabilistically without shared-parameter RL policy updates or majority-vote collapse thresholds.
- **Cordero-Encinar & Duncan · 23 Oct 2025** · [Sections 3–4, pp. 10–12, and Sections 8–9, p. 16, p. 16](<https://arxiv.org/pdf/2510.17472v2#page=16>) — Proves decoupled exponential tilting SNR monotonicity and Martingale Majority Certificates for conditionally i.i.d. rollouts, explicitly leaving correlated adaptive TTRL trajectories open.
- **He et al. · 9 Mar 2026** · [Theorem 1, p. 11, Sections 4.2.2 and 5.1, pp. 15–16, and Sections 7–8, pp. 21–23, p. 16](<https://arxiv.org/pdf/2603.08660v1#page=16>) — Proves geometric sharpening under frozen majority modes while empirically revealing positive OOD transfer from wrong-mode prompts and a sharp M ≤ 128 vs. M ≥ 512 collapse transition.
- **Wang et al. · 6 Dec 2026** · [Theorem 1, Lemma 1, and Corollary 1, pp. 3–4, p. 4](<https://arxiv.org/pdf/2611.09872v2#page=4>) — Decomposes single-step online-DPO TTRL risk under a fixed behavior policy into population-majority bias α_b and finite-rollout concentration error (K − 1) e^{−N γ^2 / 2}.

Fixed-behavior-policy single-step risk bounds, decoupled per-prompt frozen-mode tilting proofs, or i.i.d.-rollout martingale certificates do not explain cross-prompt wrong-mode transfer, the M_crit collapse transition, or adaptive stopping.

## Source

Bingxiang He, Yuxin Zuo, Zeyuan Liu, Shangziqi Zhao, Zixuan Fu, Junlin Yang, Cheng Qian, Kaiyan Zhang, Yuchen Fan, Ganqu Cui, Xiusi Chen, Youbang Sun, Xingtai Lv, Xuekai Zhu, Li Sheng, Ran Li, Huan-ang Gao, Yuchen Zhang, Bowen Zhou, Zhiyuan Liu, Ning Ding · [How Far Can Unsupervised RLVR Scale LLM Training?](<https://arxiv.org/pdf/2603.08660v1#page=16>) · ICLR 2026 · arXiv 2603.08660v1 · Section 3, Theorem 1, pp. 9–11, Sections 4.2.2 and 5.1, pp. 15–16, and Sections 7–8, pp. 21–23, p. 16.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-804) · [All questions](../../../README.md)
