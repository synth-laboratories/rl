# What first-principles theory governs the entropy–performance law, optimal entropy trajectory, and pass-at-1 versus pass-at-k inversion and support-expansion frontier in RLVR?

FRL-827 · Revision 1 · Open question · Adapted from the formulation of 28 May 2025 · [FrontierRL](https://frontierrltheory.com/questions/frl-827.html)

Exploration › RLVR entropy collapse and pass-at-k inversion · Online verifiable-reward LLM post-training with shared neural parameters · First-principles R(H) law, optimal entropy H*(t), collapse threshold and support expansion

Across large-scale RLVR runs, downstream accuracy empirically obeys R(H) = −a exp(H) + b as policy entropy H collapses, while finite-sample GRPO can boost pass-at-1 even as it shrinks large-k pass-at-k coverage on boundary prompts. Yet neither a first-principles derivation of optimal target entropy H*(t) nor a coupled parametric theory of collapse horizons and support expansion exists.

## Formulation

Consider online RLVR training of an autoregressive policy π_θ(·|x) initialized at base policy π_0 under binary verifiable reward r(x, y) in {0, 1}, with base correct-mode mass w*(x) = π_0(C_x | x) and pass-at-k score Pass_k(π; x) = 1 − (1 − π(C_x | x))^k. One-step softmax PG entropy drift obeys H(π^(t+1)|s) − H(π^t|s) ≈ −η Cov(log π^t, π^t A). While exact KL-regularized tilting monotonically amplifies every w*(x) strictly positive and cannot escape w*(x) = 0, finite-sample group size G draws all-zero rollouts with probability (1 − w*(x))^G and shared-parameter updates from easier prompts can trigger premature mode commitment destroying large-k coverage.

$$
R(\mathcal{H})=-ae^{\mathcal{H}}+b,\qquad \Delta_k(x):=\mathrm{Pass}_k(\pi_T;x)-\mathrm{Pass}_k(\pi_0;x),\qquad \tau_{\mathrm{col}}(G,\eta,\mathcal{H}_0)\ \text{and }\mathcal{H}^*(t).
$$

First, can the empirical entropy–performance conversion law R(H) = −a exp(H) + b be derived from first principles, and what optimal entropy trajectory H*(t) maximizes expected pass-at-k under covariance-controlled or clipped RLVR updates? Second, under finite group size G and shared neural parameters θ, what closed-form collapse threshold τ_col(G, η, H_0) separates positive Δ_k from pass-at-k inversion, what is the minimax pass-at-1 versus pass-at-k Pareto frontier, and under what exact parametric generalization conditions can online RLVR achieve π_T(C_x | x) strictly positive when w*(x) = o(1/G) or w*(x) = 0?

## What the evidence establishes

- **Cui et al. · 28 May 2025** · [Theorem 1, p. 9, and Sections 4.4–4.5, pp. 14–15, p. 14](<https://arxiv.org/pdf/2505.22617v1#page=14>) — Derives the covariance entropy-drift law for softmax PG and documents the empirical R(H) = −a exp(H) + b relation across RLVR runs, explicitly stating that whether an optimal target entropy exists remains open.
- **Chen et al. · 14 Aug 2025** · [Section 4.2, p. 17, p. 17](<https://arxiv.org/pdf/2508.10751v1#page=17>) — Introduces direct pass-at-k verifiable-reward training to balance exploration and exploitation empirically, explicitly leaving adaptive k-scheduling theory open.
- **Ni et al. · 14 Oct 2025** · [Theorem 1, p. 4, p. 4](<https://arxiv.org/pdf/2510.15990v1#page=4>) — Proves exact KL-regularized GRPO acts as conservative reweighting bounded by pretrained support overlap, showing why tabular Boltzmann theory cannot capture support expansion.
- **Zhou · 12 Jul 2026** · [Section 5, Proposition 1, pp. 5–6, and Section 8, p. 13, p. 6](<https://arxiv.org/pdf/2607.20543v1#page=6>) — Formalizes boundary mode-commitment pass-at-k inversion on prompts with sparse base mass w*(x), explicitly leaving coupled multi-prompt collapse-horizon dynamics and support expansion open.

Exact tabular Boltzmann tilting analyses (which predict neither pass-at-k inversion nor support expansion), empirical curve fits for R(H) = −a exp(H) + b, heuristic entropy interventions (Clip-Cov, KL-Cov), or single-prompt two-mode endpoint models without coupled neural parameter sharing do not settle these questions.

## Source

Ganqu Cui, Yuchen Zhang, Jiacheng Chen, Lifan Yuan, Zhi Wang, Yuxin Zuo, Haozhan Li, Yuchen Fan, Huayu Chen, Weize Chen, Zhiyuan Liu, Hao Peng, Lei Bai, Wanli Ouyang, Yu Cheng, Bowen Zhou, Ning Ding · [The Entropy Mechanism of Reinforcement Learning for Reasoning Language Models](<https://arxiv.org/pdf/2505.22617v1#page=14>) · ICLR 2026 · arXiv 2505.22617v1 · Theorem 1, p. 9, and Sections 4.4–4.5, pp. 14–15.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-827) · [All questions](../../../README.md)
