# What is the sharp pretraining task complexity for Bayes-optimal in-context RL from suboptimal trajectories, and what are the exact trajectory-only multi-task low-rank RL minimax rates?

FRL-723 · Revision 1 · Open question · Adapted from the formulation of 12 Oct 2023 · [FrontierRL](https://frontierrltheory.com/questions/frl-723.html)

Representation learning › In-context and multi-task reinforcement learning · Suboptimal-trajectory pretraining and low-rank multi-task MDPs · Pretraining task complexity and Bayes regret

Current in-context RL theory guarantees near-optimal test-time regret only when pretraining datasets contain optimal action labels or near-optimal expert trajectories with bounded coverage divergence, while multi-task low-rank RL without a generative model exhibits wide polynomial gaps in (H, d, N). Sharp suboptimal-data pretraining complexity and trajectory-only multi-task lower bounds remain open.

## Formulation

Let P be a prior over episodic MDPs M (tabular, low-rank with shared unknown representation φ* : S × A → ℝ^d, or general function class). During pretraining, a learner receives N tasks M_1, ..., M_N ~ P and offline datasets D_i of n trajectories collected by suboptimal behavior policies μ_i without optimal action labels. At test time on M_test ~ P, a fixed-weight causal Transformer or meta-RL algorithm interacts online for K episodes, incurring Bayes regret BR_K relative to the Bayes-optimal policy Alg*_P.

$$
\mathrm{BR}_K(\widehat{\mathrm{Alg}};\mathcal{P})\le \mathrm{BR}_K(\mathrm{Alg}^*_{\mathcal{P}};\mathcal{P})+\varepsilon K\ \text{using }N^*(K,\varepsilon,\mathfrak{M})\text{ suboptimal tasks}.
$$

When pretraining uses only suboptimal trajectories without optimal-action supervision, what is the sharp minimax pretraining task complexity N*(K, ε, M) and minimal Transformer context/width needed to attain near-Bayes-optimal in-context regret on unseen MDPs? For N source low-rank MDPs sharing φ* without a generative model, what is the exact minimax sample complexity in (H, d, A, N, log |Φ|, ε) for transferring to a target task?

## What the evidence establishes

- **Hu et al. · 8 Feb 2021** · [Section 5, Theorems 4–5, pp. 10–12, and Section 6, p. 12, p. 12](<https://arxiv.org/pdf/2102.04132v1#page=12>) — Establishes near-optimal regret for multi-task linear bandits and linear RL with shared representations while leaving computationally efficient algorithms and tighter multi-task gaps open.
- **Cheng et al. · 13 Jun 2022** · [Section 1, p. 2, Theorem 4.2, p. 8, Theorem 5.9, p. 13, and Section 6, p. 14, p. 14](<https://arxiv.org/pdf/2206.05900v1#page=14>) — Proves sample-efficiency gains of upstream multi-task representation learning in low-rank MDPs with large polynomial (H, d) factors and structural task-diversity assumptions.
- **Lee et al. · 26 Jun 2023** · [Section 6.2, Theorem 1, p. 10, and Section 7, p. 11, p. 11](<https://arxiv.org/pdf/2306.14892v1#page=11>) — Introduces Decision-Pretrained Transformers (DPT), linking supervised pretraining to posterior sampling given optimal-action labels and noting suboptimal multi-task datasets as a key open problem.
- **Lin et al. · 12 Oct 2023** · [Section 1, pp. 1–2, Theorems 6–11, pp. 6–9, and Section 6, p. 11, p. 2](<https://arxiv.org/pdf/2310.08566v1#page=2>) — Proves ReLU-attention Transformers can implement LinUCB, Thompson sampling, and UCB-VI with pretraining error scaling in expert-to-offline distribution divergence.
- **Ishfaq et al. · 18 Mar 2024** · [Section 3, Theorem 3.3, p. 6, Theorem 4.7, p. 10, and Section 6, p. 12, p. 12](<https://arxiv.org/pdf/2403.11574v1#page=12>) — Analyzes offline multi-task representation learning in low-rank MDPs under behavior-policy coverage, leaving general function classes and sharp trajectory-only lower bounds open.
- **Moeini et al. · 11 Feb 2025** · [Section 9, pp. 6–7, p. 6](<https://arxiv.org/pdf/2502.07978v1#page=6>) — Surveys theoretical and empirical in-context RL, cataloging suboptimal pretraining data, out-of-distribution generalization, and reinforcement pretraining as major open problems.
- **Berkes et al. · 6 Jan 2026** · [Section 5, Theorems 1–2, pp. 6–8, and Section 7, p. 10, p. 10](<https://arxiv.org/pdf/2601.03015v1#page=10>) — Develops Bayesian fusion of value priors and context (SPICE) to improve over suboptimal offline data in bandits and tabular MDPs, leaving general-MDP minimax task complexity open.

In-context RL guarantees requiring oracle optimal-action labels (DPT), expert algorithm trajectories (AD) with finite expert-to-offline coverage ratios, or generative-model multi-task bounds do not resolve suboptimal-data ICRL or trajectory-only multi-task lower bounds.

## Source

Licong Lin, Yu Bai, Song Mei · [Transformers as Decision Makers: Provable In-Context Reinforcement Learning via Supervised Pretraining](<https://arxiv.org/pdf/2310.08566v1#page=2>) · arXiv 2310.08566v1 · Section 1, pp. 1–2, Theorem 6, p. 6, and Section 6, p. 11, p. 2.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-723) · [All questions](../../../README.md)
