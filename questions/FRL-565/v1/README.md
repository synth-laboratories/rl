# Can regret track slow loss changes with only episode totals?

FRL-565 · Revision 1 · Open question · Adapted from the formulation of 30 Jun 2026 · [FrontierRL](https://frontierrltheory.com/questions/frl-565.html)

Learning theory › Online reinforcement learning · Episode totals in a tabular MDP · Expected regret

When losses change slowly across episodes, a learner that observes each step loss can use that stability to reduce regret. Does the same guarantee hold when the learner sees the trajectory and a single total loss?

## Formulation

Take a layered tabular MDP with S nonterminal states, A actions, H steps per episode, a fixed start s₀ and a fixed unknown transition kernel P. At the start of episode t an adversary chooses a loss table ℓₜ with entries in [0,1]. It knows the learning algorithm, past trajectories and previous totals. It has no access to the learner’s private randomness beyond that history. The learner selects a randomized Markov policy πₜ from its history and observes states and actions. The only loss feedback is the exact sum of the H incurred losses, revealed at the end. Write Vᵖ(s;ℓ) for the expected loss from state s onward under policy p and kernel P, with zero terminal value. Let V₁=E[Σₜ₌₁ᵀ⁻¹ ‖ℓₜ₊₁−ℓₜ‖₁], summing absolute changes over all state-action pairs. For each t and pair (s,a), take the variance of V under πₜ and ℓₜ at the random next state s′ drawn from P given (s,a). Weight it by the probability that πₜ visits (s,a) under P. Let Q be the expectation of the sum of these weighted variances over t and (s,a).

$$
\mathbb E\!\left[\sum_{t=1}^T\bigl(V^{\pi_t}(s_0;\ell_t)-V^\pi(s_0;\ell_t)\bigr)\right]\le \widetilde O\!\left(\sqrt{H^3 S^2 A V_1}+\sqrt{S^2 A Q}+H^3S^2A+H^{3/2}S^3A+H^{3/2}S^{5/2}A^{3/2}\right).
$$

Can one learner, given T and neither variation measure, attain the bound for every such MDP and adversary and every fixed Markov comparator π? Take expectations over the learner, transitions and any adversary randomness. Hide only universal constants and logarithmic factors in T. We use T≥max{2,S,A} and ask for the path-length branch of Theorem 4.2 under the aggregate feedback proposed in Section 6.

## What the evidence establishes

- **Li et al. · 2 Dec 2026** · [Theorem 4.2 and Section 2.3, p. 5, p. 9](<https://arxiv.org/pdf/2606.31769v2#page=9>) — The authors establish the displayed guarantee with all H incurred step losses revealed. Their bound can also adapt to first- and second-order loss measures.
- **Ito et al. · 27 Oct 2025** · [Section 2, p. 4, and Theorem 3, p. 9, p. 9](<https://arxiv.org/pdf/2510.17103v2#page=9>) — With unit episode loss normalization, even a bounded observation whose conditional mean is the trajectory total permits square-root worst-case regret in the number of episodes. The stochastic guarantee adapts to gaps. The adversarial bound has no temporal variation term.
- **Levy et al. · 17 Dec 2026** · [Theorem 6.1, and Proposition F.3 on p. 41, p. 8](<https://arxiv.org/pdf/2611.36067v2#page=8>) — Theorem 6.1 bounds worst-case regret with high probability for unknown tabular transitions and episode totals. Proposition F.3 rules out unbiased estimation of a discounted training target under its survival-weight condition. The target here is undiscounted.

Every episode provides one undiscounted sum after the trajectory. Regret uses the undiscounted total and a fixed Markov comparator. The loss-variation and transition-variance terms are evaluated under the true loss sequence and dynamics. The question permits unrestricted computation.

## Source

Mingyi Li, Taira Tsuchiya, Kenji Yamanishi · [Policy Optimization Achieves Data-Dependent Regret Bounds in MDPs with Unknown Transitions](<https://arxiv.org/pdf/2606.31769v2#page=10>) · arXiv 2606.31769v2 · Section 6, p. 10. Sections 2.1–2.3, pp. 3–5, and Theorem 4.2, p. 9, p. 10.

[First formulation · June 2026 preprint, Section 6, p. 10](<https://arxiv.org/pdf/2606.31769v1#page=10>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-565) · [All questions](../../../README.md)
