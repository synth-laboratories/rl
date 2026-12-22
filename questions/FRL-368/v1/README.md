# Can a bandit with noisy drifting rewards attain a logarithm-free minimax rate?

FRL-368 · Revision 1 · Open question · Posed 19 Oct 2026 · [FrontierRL](https://frontierrltheory.com/questions/frl-368.html)

Learning theory › Nonstationary bandits · Variance and drift budgets · Dynamic regret

Even when rewards are nearly deterministic, the learner must occasionally check whether an unplayed arm has improved. The question asks whether the joint learning and monitoring cost can be matched without an extra logarithmic factor.

## Formulation

An oblivious environment fixes laws ν_{t,a} on [0,1] for each of A≥2 arms and T≥2 rounds. Draws are independent across rounds. The learner sees only the reward of the arm selected at that round. Let μ_{t,a} and σ²_{t,a} denote the means and variances. The learner receives A,T and supplied budgets B in [0,T−1], Q in (0,T/4], with Σ_{t=2}^T max_a |μ_{t,a}−μ_{t−1,a}|≤B and Σ_t max_a σ²_{t,a}≤Q. It knows neither the individual reward laws nor where they change. Let R*(A,T;Q,B) be the infimum over nonanticipating randomized policies of the supremum over this class of expected dynamic regret, the sum of the difference between the greatest mean and that of the chosen arm at each round.

$$
R^*(A,T;Q,B)= \Theta\!\left(\min\{T,A+\sqrt{AQ}+(AQBT)^{1/3}+\sqrt{AT}\min\{B,\sqrt B\}\}\right)
$$

Can universal positive constant lower and upper multiples of the displayed expression hold uniformly over all admissible A,T,Q,B? The October 2026 preprint reports an upper bound with an extra logarithmic factor for positive variance and a constant-factor characterization for Q=0. Even with B=0, the reward laws and variances may vary across rounds while their means stay fixed.

## What the evidence establishes

- **Zhang · 19 Oct 2026** · [Theorem 4.1, p. 7](<https://arxiv.org/pdf/2610.26116v1#page=7>) — The preprint reports the proposed expression as a lower bound up to a universal constant and an upper bound up to one logarithm of AT. The upper bound removes this logarithm when Q is zero.
- **Wei et al. · Dec 2016** · [Theorem 3.1, p. 4](<https://proceedings.neurips.cc/paper_files/paper/2016/file/405e28906322882c5be9b4b27f4c35fd-Paper.pdf#page=4>) — Earlier variance-sensitive tracking gave a polylogarithmic regret rate combining statistical variation and a square-root monitoring term. It uses full-vector variance and counts initial mean variation, so it does not give the stated all-budget bound.
- **Wang et al. · May 2025** · [Theorem 4.1, p. 4](<https://raw.githubusercontent.com/mlresearch/v258/main/assets/wang25g/wang25g.pdf#page=4>) — The linear-bandit lower bound also separates statistical and monitoring terms. Its finite-arm specialization in Corollary 5.4 is stated for budgets bounded below, and the paper's Remark 5.6 discusses the loss in arm dependence.

Both budgets are supplied. The source separately proves a cost of unknown-budget adaptation even with deterministic rewards.

## Source

Xiaojin Zhang · [Variance-Aware Non-Stationary Bandits: All-Budget Regret Bounds and Adaptation Costs](<https://arxiv.org/pdf/2610.26116v1#page=7>) · arXiv 2610.26116v1 · After Theorem 4.1; also Section 8, p. 22, p. 7.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-368) · [All questions](../../../README.md)
