# Can online kernel-based reinforcement learning achieve order-optimal regret across all Matérn smoothness regimes?

FRL-621 · Revision 1 · Open question · Adapted from the formulation of 21 Jun 2024 · [FrontierRL](https://frontierrltheory.com/questions/frl-621.html)

Exploration › Kernel-based RL · Episodic RKHS MDPs · Order-optimal regret

Existing analyses of optimistic kernelized value iteration incur super-linear regret or lose the optimal RKHS exponent once the Matérn smoothness ν is small relative to dimension d. Can an online kernel-based RL algorithm achieve order-optimal regret matching the RKHS lower bound across the full smoothness range?

## Formulation

Consider an episodic MDP of horizon H on a compact state-action domain Z⊂ℝᵈ where, for every bounded value function V:S→[0,H] and step h, the Bellman backup T_h V lies in the ball of radius B in a known reproducing kernel Hilbert space H_k (for example, a Matérn kernel of smoothness positive ν with effective dimension γ_T = Õ(T^(d/(2ν+d)))). Over T episodes of online interaction, the learner seeks regret R_T matching the minimax RKHS rate.

$$
R_T\;\le\; \widetilde{O}\!\left(\mathrm{poly}(H)\,\sqrt{\gamma_T\,T}\right)\quad \text{for all }\nu>0\text{ and }d\ge 1.
$$

Does there exist an online kernel-based reinforcement learning algorithm that achieves order-optimal regret Õ(poly(H) √(γ_T T)) (matching the lower bound Ω(T^((ν+d)/(2ν+d))) up to polylogarithmic factors) across all Matérn smoothness parameters positive ν, including rough kernels with ν ≤ d/2?

## What the evidence establishes

- **Vakili · 21 Jun 2024** · [Sections 3–4, pp. 2–4, p. 3](<https://arxiv.org/pdf/2406.15250v1#page=3>) — Reviews why standard optimistic kernelized value iteration suffers covering-number inflation from adaptive value functions and poses achieving order-optimal √(γ_T T) regret across general kernels as a COLT open problem.

The question concerns online episodic RL (not single-step kernel bandits) with general Bellman-closed RKHS transitions and arbitrary Matérn smoothness positive ν. Bounds requiring ν above d/2 or extra transition-regularity assumptions do not settle the full range.

## Source

Sattar Vakili · [Open Problem: Order Optimal Regret Bounds for Kernel-Based Reinforcement Learning](<https://arxiv.org/pdf/2406.15250v1#page=3>) · arXiv 2406.15250v1 · Section 4, Open Problem, p. 3.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-621) · [All questions](../../../README.md)
