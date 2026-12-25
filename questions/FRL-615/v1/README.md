# Can a polynomial-time algorithm achieve √K regret in adversarial linear MDPs with unknown transitions and bandit feedback?

FRL-615 · Revision 1 · Open question · Adapted from the formulation of 17 Oct 2023 · [FrontierRL](https://frontierrltheory.com/questions/frl-615.html)

Exploration › Adversarial linear MDPs · Unknown transitions and bandit losses · Polynomial-time √K regret

For adversarial linear MDPs with unknown transitions and bandit feedback, an exponential-time algorithm achieves Õ(√K) regret while the best polynomial-time methods stall at Õ(K^(3/4)) or Õ(K^(2/3)). Can a polynomial-time learner attain Õ(poly(d,H) √K) regret?

## Formulation

Consider an episodic linear MDP of horizon H with feature map φ:S×A→ℝᵈ (‖φ(s,a)‖₂≤1), unknown time-homogeneous transition kernels P_h(s'|s,a)=⟨φ(s,a), μ_h(s')⟩, and oblivious adversarial linear losses ℓ_{k,h}(s,a)=⟨φ(s,a), θ_{k,h}⟩ in [0,1] chosen for each episode k=1,…,K. The learner observes only the visited states and scalar losses along its trajectory (bandit feedback) and competes with the best fixed Markov policy.

$$
R_K\le \widetilde{O}\!\left(\mathrm{poly}(d,H)\sqrt{K}\right)\qquad \text{in }\mathrm{poly}(d,H,A,K)\text{ total time}.
$$

Does there exist a polynomial-time algorithm (in d, H, A, K) achieving expected regret Õ(poly(d,H) √K) in adversarial linear MDPs with unknown transitions and bandit feedback?

## What the evidence establishes

- **Luo et al. · 18 Jul 2021** · [Theorem 1, pp. 2–4, p. 3](<https://arxiv.org/pdf/2107.08346v1#page=3>) — Obtains polynomial-time policy-optimization regret Õ(K^(6/7)) for adversarial linear MDPs with unknown transitions and bandit feedback.
- **Dai et al. · 1 Jun 2023** · [Theorem 1, pp. 2–4, p. 3](<https://arxiv.org/pdf/2301.12942v2#page=3>) — Improves polynomial-time regret under unknown transitions and bandit feedback to Õ(K^(6/7)) and Õ(K^(3/4)) via refined covariance estimation.
- **Liu et al. · 17 Oct 2023** · [Section 1, Table 1 and p. 4, p. 4](<https://arxiv.org/pdf/2310.11550v1#page=4>) — Proves Õ(√K) regret is statistically achievable via an exponential-time reduction, explicitly leaving polynomial-time Õ(√K) regret under unknown transitions and bandit feedback open.

Full-information loss feedback, known transition kernels, or computationally intractable policy-cover reductions are excluded. The algorithm must be polynomial-time and handle unknown linear transitions under bandit loss feedback.

## Source

Haolin Liu, Chen-Yu Wei, Julian Zimmert · [Towards Optimal Regret in Adversarial Linear MDPs with Bandit Feedback](<https://arxiv.org/pdf/2310.11550v1#page=4>) · arXiv 2310.11550v1 · Section 1, p. 4, and Table 1.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-615) · [All questions](../../../README.md)
