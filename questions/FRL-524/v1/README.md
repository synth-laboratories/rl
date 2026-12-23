# Can rewards be recovered from dynamic choices without exponential horizon cost?

FRL-524 · Revision 1 · Open question · Adapted from the formulation of 29 May 2023 · [FrontierRL](https://frontierrltheory.com/questions/frl-524.html)

Learning theory › Offline inverse reinforcement learning · Passive dynamic discrete choice · Pointwise reward estimation error

A long sequence of choices can reveal a person's reward even when their decisions are noisy and their rewards are hidden. Does the cost of recovering that reward have to grow exponentially with the planning horizon?

## Formulation

Take a finite H-stage Markov decision process with finite action set A, a fixed start, unknown transition kernels Pₕ and unknown deterministic rewards rₕ in [0,1]. Observe n independent trajectories of states and actions from one behavior policy, without reward labels. At each stage the policy draws an action with probability proportional to exp(Qₕ(s,a)). The action values satisfy Qₕ = rₕ + γPₕVₕ₊₁ for known human discount γ in [0,1], where Vₕ is the behavior-policy average of Qₕ and Vₕ₊₁ is zero after the final decision stage. Both rₕ and Qₕ are linear in the known features φ(s,a) in ℝᵈ, with stage-dependent coefficients. Require action values in [0,H], reward coefficients to have norm at most √d and features to have Euclidean norm at most one. The supplied action-value parameter class obeys the parameter norm bound H√d and a log covering-number bound of order d log n in the infinity norm at resolution 1/n for every integer n≥2. A known anchor action satisfies φ(s,a₀)=0 for every state, so its rewards and action values are zero. For the observed unweighted design write Λₕ=Σᵢφ(sₕⁱ,aₕⁱ)φ(sₕⁱ,aₕⁱ)ᵀ and write ‖u‖ₘ=√(uᵀMu).

$$
|\widehat r_h(s,a)-r_h(s,a)|\le C\|\phi(s,a)\|_{(\Lambda_h+I)^{-1}}\left[\sqrt d+(1+\gamma)|A|dH g(H)\sqrt{\log(nH/\delta)}\right],\quad \log g(H)=o(H).
$$

Does any estimator using only those trajectories and the stated model information achieve this bound simultaneously at all stages and state-action pairs with probability at least one minus δ, for every problem in the stated class, n at least two and δ between zero and one? Require a single positive function g of H and one constant C independent of the instance and all problem parameters, with the covering-number constant fixed. Fixing unit ridge regularization and asking for a uniformly subexponential multiplier makes the authors’ request for improved horizon dependence precise.

## What the evidence establishes

- **Li et al. · 3 Jul 2023** · [Theorem 3.5 and Equation (8), p. 6](<https://arxiv.org/pdf/2305.18438v3#page=6>) — Theorem 3.3 on p. 5 controls average probability error without exponential dependence on the horizon. Recovering the choice values and regressing the reward gives Theorem 3.5 with g(H) equal to exp(H).
- **Schlaginhaufen & Kamgarpour · 6 Aug 2026** · [Theorem 4.4, with Section 4.4 on p. 9, p. 7](<https://arxiv.org/pdf/2605.14599v2#page=7>) — Fast parameter estimation in a local Hessian norm is available for demonstrations from a maximum-entropy expert with known dynamics. The norm and choice model differ from the empirical feature norm and dynamic choice model here.
- **Kang et al. · 4 Jun 2026** · [Theorem 13, with the model in Section 3.1, p. 25](<https://arxiv.org/pdf/2502.14131v8#page=25>) — Expected squared action-value error decreases with sample size and optimization time for a stationary entropy-regularized expert. The rate uses a quantitative identification constant and measures error under the expert occupancy.
- **Li et al. · May 2024** · [Theorem 4.4, p. 6](<https://proceedings.mlr.press/v238/li24l/li24l.pdf#page=6>) — Stepwise preference queries involving a known default give an integrated reward error bound. A passive record of a dynamic chooser supplies a different observation law.

The target is pointwise recovery of anchored stage rewards in the empirical feature norm. Directions rarely sampled by the behavior policy can have large uncertainty. The additional assumptions used for planning in Section 4 are outside this question.

## Source

Zihao Li, Zhuoran Yang, Mengdi Wang · [Reinforcement Learning with Human Feedback: Learning Dynamic Choices via Pessimism](<https://arxiv.org/pdf/2305.18438v3#page=6>) · arXiv 2305.18438v3 · Section 3.2, paragraph after Theorem 3.5 and before Remark 3.6, p. 6.

[Original formulation · May 2023 preprint, p. 6](<https://arxiv.org/pdf/2305.18438v1#page=6>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-524) · [All questions](../../../README.md)
