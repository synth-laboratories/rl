# What is the exact horizon exponent in dynamic regret for model-free non-stationary episodic MDPs with unknown variation budget?

FRL-636 · Revision 1 · Open question · Adapted from the formulation of 7 Oct 2020 · [FrontierRL](https://frontierrltheory.com/questions/frl-636.html)

Exploration › Non-stationary RL · Episodic tabular MDPs · Minimax horizon exponent

In non-stationary episodic tabular MDPs with variation budget Δ, model-free RestartQ-UCB matches the lower bound in states, actions, variation, and total steps T, yet leaves an H^(1/3) gap in the horizon H (and further overhead when Δ is unknown). Can a model-free learner close the H^(1/3) gap?

## Formulation

Consider a non-stationary episodic tabular MDP over M episodes of horizon H (total steps T = M H), with S states, A actions, time-varying transitions P_h^m, and rewards r_h^m in [0, 1] subject to cumulative variation budget Δ = ∑_{m=1}^{M−1} ∑_{h=1}^H sup_{s,a} (|r_h^{m+1}(s,a) − r_h^m(s,a)| + ||P_h^{m+1}(·|s,a) − P_h^m(·|s,a)||_1). Dynamic regret is R(T) = ∑_{m=1}^M (V_1^{*,m}(s_1^m) − V_1^{π_m,m}(s_1^m)).

$$
\Omega\!\left((SA\Delta)^{1/3} H^{2/3} T^{2/3}\right) \le \inf_{\mathrm{alg}}\sup_{\mathcal{M}(\Delta)} \mathbb{E}\bigl[\mathcal{R}(T)\bigr] \le \widetilde{O}\!\left((SA\Delta)^{1/3} H T^{2/3}\right).
$$

Determine the exact minimax horizon exponent α in [2/3, 1] for non-stationary episodic tabular MDPs with variation budget Δ, and in particular determine whether a model-free algorithm without prior knowledge of Δ can achieve Õ((SAΔ)^(1/3) H^(2/3) T^(2/3)) dynamic regret or whether the lower bound can be tightened to H.

## What the evidence establishes

- **Mao et al. · 7 Oct 2020** · [Theorems 1–3, pp. 6 and 9–10, p. 9](<https://arxiv.org/pdf/2010.03161v1#page=9>) — Proves model-free RestartQ-UCB attains Õ(S^(1/3) A^(1/3) Δ^(1/3) H T^(2/3)) dynamic regret when Δ is known alongside a lower bound of Ω(S^(1/3) A^(1/3) Δ^(1/3) H^(2/3) T^(2/3)).
- **Wei & Luo · 10 Feb 2021** · [Theorem 2, p. 5, Section 5, p. 10, and Theorem 28, p. 30, p. 10](<https://arxiv.org/pdf/2102.05406v1#page=10>) — Removes prior knowledge of Δ via the black-box MASTER reduction while preserving the underlying horizon dependence of the base stationary learner.
- **Jali et al. · 23 Apr 2025** · [Section 3, p. 6, p. 6](<https://arxiv.org/pdf/2504.16415v1#page=6>) — Studies policy-based natural actor-critic methods in average-reward non-stationary MDPs, conjecturing that remaining rate gaps stem from analysis slack in drifting baselines.

The gap concerns the non-trivial regime Δ ≥ SAH/T with unnormalized stage rewards in [0, 1]. Stationary MDPs (Δ = 0) are already tight in H via reference-advantage decomposition.

## Source

Weichao Mao, Kaiqing Zhang, Ruihao Zhu, David Simchi-Levi, Tamer Başar · [Model-Free Non-Stationary RL: Near-Optimal Regret and Applications in Multi-Agent RL and Inventory Control](<https://arxiv.org/pdf/2010.03161v1#page=9>) · arXiv 2010.03161v1 · Theorems 1–3 and Section 5, pp. 6–10, p. 9.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-636) · [All questions](../../../README.md)
