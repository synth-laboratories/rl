# Can a single deployable policy achieve policy-class-independent √(log|A|/n) zero-shot generalization error in multi-environment offline RL, and what rates hold under non-i.i.d. curricula?

FRL-766 · Revision 1 · Open question · Adapted from the formulation of 11 Mar 2025 · [FrontierRL](https://frontierrltheory.com/questions/frl-766.html)

Learning theory › Single-policy zero-shot generalization in multi-environment offline RL · Multi-environment offline RL over n training MDPs with unseen test contexts · Single-policy Õ(poly(H)√(log|A|/n)) seed-generalization error and non-i.i.d. curricula

In multi-environment offline RL across n training environments, pessimistic empirical risk minimization (PERM) outputs a single policy with seed-generalization error scaling as √(log N(Π, ε)/n), whereas model-free mirror descent (PPPO) removes policy-class complexity to √(log|A|/n) by outputting a uniform mixture over n policies. Whether a single policy can achieve the policy-class-independent rate—and how zero-shot guarantees behave under non-i.i.d. environment selection—remains open.

## Formulation

An offline learner observes K trajectories from each of n training MDPs M_1, …, M_n drawn i.i.d. from a context distribution C and seeks a policy minimizing zero-shot suboptimality SubOpt(π) := E_{M ~ C}[V_M^{π*}(x_1) − V_M^π(x_1)] on unseen test environments without test-time interaction. The suboptimality decomposes into environment generalization error I_1 and average offline coverage error I_2 = (1/n) Σ_{i=1}^n Σ_{h=1}^H E_{i,π*}[Γ_{i,h}(s_h, a_h)]. PERM achieves I_1 = Õ(H√(log N(Π, ε)/n)) with a single policy in Π, while PPPO attains I_1 = 10√(H^2 log|A|/n) with the randomized ensemble Unif(π_1, …, π_n).

$$
\mathrm{SubOpt}(\hat{\pi})\le\widetilde{O}\bigl(\mathrm{poly}(H)\sqrt{\log|\mathcal{A}|/n}\bigr)+I_2\quad\text{for a single }\hat{\pi}\in\Pi\text{ and non-i.i.d. }M_{1:n}.
$$

First, does there exist an offline RL algorithm returning a single stationary policy (without randomizing over n iterates or storing n separate pessimistic critics) whose zero-shot environment-generalization error achieves Õ(poly(H)√(log|A|/n)), unifying PERM and PPPO? Second, what sharp zero-shot generalization rates hold when training environments M_1, …, M_n are sampled non-i.i.d. via adaptive replay or curriculum distributions?

## What the evidence establishes

- **Wang et al. · 11 Mar 2025** · [Proposition 4.1, Theorems 5.6 and 5.10, p. 10, and Section 7, p. 13, p. 10](<https://arxiv.org/pdf/2503.07988v1#page=10>) — Proves context-blind single-MDP PEVI fails on zero-shot generalization, establishes the contrasting PERM and PPPO bounds, and explicitly poses unifying single-policy output with √(log|A|/n) error and relaxing i.i.d. training environments.
- **Ye et al. · Jul 2023** · [Theorem 5.1, p. 8, and Section 6, p. 9, p. 8](<https://proceedings.mlr.press/v202/ye23a/ye23a.pdf#page=8>) — Establishes O(log N(Π, ε/(12H)) / ε^2) training-environment complexity for online OMERM while leaving non-i.i.d. and out-of-distribution environment shifts open.
- **Ghosh et al. · 13 Jul 2021** · [Section 6, pp. 7–9, p. 8](<https://arxiv.org/pdf/2107.06277v1#page=8>) — Shows empirically that KL-linked policy ensembles (LEEP) improve zero-shot generalization over single policies without resolving whether single-policy distillation preserves ensemble seed complexity.
- **Chapman et al. · Dec 2025** · [Section 6, pp. 9–10, p. 10](<https://papers.neurips.cc/paper_files/paper/2025/file/6f157df51ed25aa9c529288b0e8291cc-Paper-Conference.pdf#page=10>) — Introduces first-order Context-Enhanced Bellman Equations for smooth continuous context spaces while leaving offline multi-environment zero-shot generalization and non-i.i.d. curricula open.

Randomized mixture outputs Unif(π_1, …, π_n), single-MDP offline RL bounds, or online i.i.d.-environment uniform-convergence bounds scaling with log N(Π, ε) do not resolve single-policy policy-class-independent offline ZSG or non-i.i.d. environment curricula.

## Source

Zhiyong Wang, Chen Yang, John C. S. Lui, Dongruo Zhou · [Provable Zero-Shot Generalization in Offline Reinforcement Learning](<https://arxiv.org/pdf/2503.07988v1#page=10>) · ICML 2025 · arXiv 2503.07988v1 · Section 5.3, Theorem 5.10, p. 10, and Section 7, p. 13.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-766) · [All questions](../../../README.md)
