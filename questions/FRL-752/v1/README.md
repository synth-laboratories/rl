# Is horizon-free regret achievable in adversarial unknown-transition MDPs under total-return normalization Σ_h r_k(s_h, a_h) ≤ 1 and under bandit feedback?

FRL-752 · Revision 1 · Open question · Adapted from the formulation of 15 May 2023 · [FrontierRL](https://frontierrltheory.com/questions/frl-752.html)

Exploration › Horizon-free adversarial RL under total-return normalization · Adversarial unknown-transition episodic linear mixture MDPs · Polylog(H) cumulative regret under spiky rewards and bandit feedback

Stochastic episodic tabular and linear mixture MDPs admit horizon-free polylog(H) regret under total-return normalization Σ_{h=1}^H r_h ≤ 1. In adversarial unknown-transition linear mixture MDPs, existing horizon-free bounds critically require uniform per-step scaling r_k(s, a) ≤ 1/H and full-information feedback—leaving spiky total-return normalization and bandit feedback open.

## Formulation

Consider a time-homogeneous episodic linear mixture MDP with horizon H, unknown transition kernel P(s' | s, a) = ⟨φ(s' | s, a), θ*⟩ (θ* in ℝ^d), and adversarially chosen episode rewards r_k : S × A → [0, 1] satisfying trajectory-wise total-return normalization ∑_{h=1}^H r_k(s_h, a_h) ≤ 1 almost surely (without uniform per-step bound r_k(s, a) ≤ 1/H). Over K episodes, the learner receives either full-information reward feedback or bandit feedback along visited transitions.

$$
\sum_{h=1}^{H} r_k(s_h,a_h)\in [0,1]\ \Longrightarrow\ \mathrm{Regret}(K)\le\widetilde{O}\bigl(\mathrm{poly}(d)\sqrt{K}\,\mathrm{polylog}(H,|S|,|A|,K)\bigr).
$$

Under general total-return normalization ∑_{h=1}^H r_k(s_h, a_h) ∈ [0, 1] without r_k(s, a) ≤ 1/H, does there exist an algorithm attaining horizon-free regret Õ(poly(d) √K · polylog(H, |S|, |A|, K)) in adversarial unknown-transition tabular or linear mixture MDPs under (i) full-information adversarial rewards and (ii) bandit adversarial feedback?

## What the evidence establishes

- **Zhang et al. · Aug 2021** · [Theorem 1, p. 2, p. 2](<https://proceedings.mlr.press/v134/zhang21b/zhang21b.pdf#page=2>) — Resolves the stochastic tabular horizon-free conjecture under total-return normalization ∑_{h=1}^H r_h ≤ 1 with polylogarithmic horizon dependence.
- **Zhou & Gu · 23 May 2022** · [Theorem 4.1, p. 7, p. 7](<https://arxiv.org/pdf/2205.11507v1#page=7>) — Achieves computationally efficient horizon-free Õ(d √K + d^2) regret in stochastic linear mixture MDPs under total-return normalization via variance-uncertainty-aware weighted regression.
- **Ji et al. · 15 May 2023** · [Section 1, p. 2, Assumption 3.1, p. 5, and Section 7, p. 13, p. 13](<https://arxiv.org/pdf/2305.08359v1#page=13>) — Proves the first horizon-free regret bound for adversarial linear mixture MDPs under full information and Assumption 3.1 (r_k ≤ 1/H), explicitly leaving general total-return normalization ∑_h r_k ≤ 1 open.
- **Zhang et al. · May 2024** · [Theorem 1, p. 3, p. 3](<https://proceedings.iclr.cc/paper_files/paper/2024/file/ee1e549d6fb7c58ed06557bfc264335c-Paper-Conference.pdf#page=3>) — Extends stochastic horizon-free regret to general linear MDPs under total-return normalization without addressing adversarial rewards or bandit feedback.

Stochastic-reward horizon-free algorithms, adversarial bounds requiring uniform per-step reward scaling r_k(s, a) ≤ 1/H, known-transition adversarial MDPs, or adversarial bandit-feedback bounds incurring poly(H) factors do not settle the question.

## Source

Kaixuan Ji, Qingyue Zhao, Jiafan He, Weitong Zhang, Quanquan Gu · [Horizon-free Reinforcement Learning in Adversarial Linear Mixture MDPs](<https://arxiv.org/pdf/2305.08359v1#page=13>) · ICLR 2024 · arXiv 2305.08359v1 · Section 1, p. 2, Assumption 3.1, p. 5, and Section 7, p. 13.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-752) · [All questions](../../../README.md)
