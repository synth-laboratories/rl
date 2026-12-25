# Can standard Q-learning with overestimation bias admit multiple non-optimal approximate fixed points, and what is the finite-time sample complexity of correlated Clipped Double Q-learning?

FRL-830 · Revision 1 · Open question · Adapted from the formulation of 29 Sept 2021 · [FrontierRL](https://frontierrltheory.com/questions/frl-830.html)

Optimization › Overestimation fixed points and Clipped Double Q · Approximate Bellman fixed points under estimation noise and correlated dual critics · Fixed-point uniqueness in standard Q-learning and Clipped Double Q finite-time rates

Double Q-learning and Clipped Double Q-learning (used in TD3 and SAC) can harbor multiple non-optimal approximate fixed points because their expected backup sensitivity ∂f_s/∂x_i can exceed 1. Standard Q-learning's single-maximum backup always has derivatives in [0, 1], leaving open whether overestimation bias can still induce multiple fixed points under value-dependent or correlated approximation errors, and leaving finite-time rates for correlated Clipped Double Q-learning open.

## Formulation

Model approximation error in Bellman backups by zero-mean perturbations e(s, a) (or pairs e_1, e_2) and define an approximate fixed point V in ℝ^|S| by E[T_alg V] = V, where f_s(X) = E[(T_alg V)(s)] with X_a = (TV)(s, a). For Double and Clipped Double Q-learning, ∂f_s / ∂x_i strictly exceeding 1 creates multiple suboptimal fixed points even in a two-state MDP. For standard Q-learning, f_s^std(X) = E_e[max_a (x_a + e(s, a))] satisfies Σ_a ∂f_s^std/∂x_a = 1 with ∂f_s^std/∂x_a in [0, 1] everywhere.

$$
V(s)=\mathbb{E}_e\!\Bigl[\max_{a\in\mathcal{A}}\bigl(R(s,a)+\gamma\mathbb{E}[V(s')]+e(s,a;V)\bigr)\Bigr]\ \text{unique},\qquad \mathrm{Rate}(\text{correlated Clipped Double Q}).
$$

First (Ren et al.'s Open Question), does standard Q-learning with overestimation bias always possess a unique approximate fixed point across all finite MDPs and realistic approximation-error laws e(s, a; V) (including state-coupled or value-dependent errors where the Jacobian loses non-expansiveness), or can overestimation induce multiple suboptimal fixed points? Second, what is the sharp finite-time sample complexity and bias-control trade-off of Clipped Double Q-learning with shared-buffer correlated dual critics?

## What the evidence establishes

- **Xiong et al. · 12 Oct 2020** · [Section 3, pp. 5–8, and Section 4, p. 9, p. 9](<https://arxiv.org/pdf/2009.14257v2#page=9>) — Proves the first finite-time sample-complexity bounds for tabular synchronous and asynchronous Double Q-learning, without analyzing Clipped Double Q-learning under correlated dual critics.
- **Ren et al. · 14 Jan 2022** · [Section 3.2, Proposition 2, p. 4, Remark, p. 5, and Appendix A.5, Proposition 6, p. 5](<https://arxiv.org/pdf/2109.14419v3#page=5>) — Proves existence of multiple non-optimal approximate fixed points in Double and Clipped Double Q-learning, shows Proposition 2 never fires for standard Q-learning, and explicitly poses whether standard Q-learning with overestimation bias can have multiple fixed points.
- **Chen et al. · 3 May 2022** · [Appendix D.1, Equation (17), p. 20, p. 20](<https://arxiv.org/pdf/2203.02628v2#page=20>) — Underscores fixed-point uniqueness as a recurring open obstruction when nonlinear Bellman backups interact with function approximation and truncation.

V-independent noise models where f^std(TV) is trivially a γ-contraction in ℓ_∞, tabular unclipped Double Q-learning sample-complexity bounds, or heuristic bounding modifications do not resolve standard Q-learning fixed-point multiplicity under realistic value-dependent errors or finite-time convergence of correlated Clipped Double Q-learning.

## Source

Zhizhou Ren, Guangxiang Zhu, Hao Hu, Beining Han, Jianglun Chen, Chongjie Zhang · [On the Estimation Bias in Double Q-Learning](<https://arxiv.org/pdf/2109.14419v3#page=5>) · NeurIPS 2021 · arXiv 2109.14419v3 · Section 3.2, Proposition 2, p. 4, Remark, p. 5, and Appendix A.5, Proposition 6.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-830) · [All questions](../../../README.md)
