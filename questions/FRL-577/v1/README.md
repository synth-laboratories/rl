# What reward does REINFORCE approach when the environment inverts its preferences?

FRL-577 · Revision 1 · Open question · Adapted from the formulation of 15 Feb 2021 · [FrontierRL](https://frontierrltheory.com/questions/frl-577.html)

Optimization › Policy gradient · Three actions with modified execution · Expected executed reward

A learner proposes a distribution over three actions. The environment favors the actions the learner would choose least often. Does the expected reward of the executed action converge?

## Formulation

Each episode lasts one step. Start with three real logits x₀=(0,0,0). At time t let p be the softmax of the current logits and draw the executed action A from the softmax of −3p, conditional on the past. Actions 1, 2 and 3 pay 1, 0 and −1 respectively. Use the observed action in the score of the proposed policy. Let m be the largest logit and j the first index attaining it. For the basis vector eᵢ, the next logits equal the current logits plus 0.1 times the sum of two terms. The score term is the realized reward times (e_A−p). The second term is −sign(m)eⱼ if the absolute value of m exceeds one and zero otherwise. Compute both terms before the update.

$$
p_t=\operatorname{softmax}(x_t),\quad q_t=\operatorname{softmax}(-3p_t),\quad L=\lim_{t\to\infty}\mathbb E[q_{t,1}-q_{t,3}].
$$

Determine whether L exists and give its value if it does. The expectation averages over all training histories at a fixed episode. The conditional reward along a single run and the average reward over earlier episodes are different quantities.

## What the evidence establishes

- **Langlois & Everitt · 30 Jun 2021** · [Figure 11c and Table 3, pp. 15–16, and Theorems 6–8, pp. 6–7, p. 16](<https://arxiv.org/pdf/2102.07716v2#page=16>) — The paper reports finite-run REINFORCE behavior. Its convergence theorems analyze Q-learning, Virtual Sarsa and Empirical Sarsa.
- **Mei et al. · 27 Feb 2024** · [Algorithm 1 and Theorem 5.1, arXiv PDF pp. 3 and 6, p. 6](<https://arxiv.org/pdf/2402.17235v1#page=6>) — This proves asymptotic convergence for a constant-step stochastic gradient bandit with actions sampled from the policy used in the score term. The action law and score term differ in the Exp Inverting Bandit.
- **Basu et al. · 2 Feb 2026** · [Theorem 2 and Eq. (5), arXiv PDF pp. 5–6, and Theorem 4, p. 36, p. 5](<https://arxiv.org/pdf/2512.20576v2#page=5>) — Performative policy gradient differentiates the policy-dependent environment. Its convergence result concerns that update under structured performative dynamics.

The authors ask for a characterization of REINFORCE in the Exp Inverting Bandit. This version asks for a marginal limit using the tabular defaults in their code, edlanglois/mamdp at commit 9592a18172aca076e12a313882e028c49fae0e44, with exact arithmetic. The launch settings for Figure 11c remain unverified.

## Source

Eric D. Langlois, Tom Everitt · [How RL Agents Behave When Their Actions Are Modified](<https://arxiv.org/pdf/2102.07716v2#page=16>) · arXiv 2102.07716v2 · Appendix C.5 after Table 3, p. 16, and Figure 11c, p. 15, p. 16.

[Langlois and Everitt, Appendix C.5, first public version p. 16](<https://arxiv.org/pdf/2102.07716v1#page=16>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-577) · [All questions](../../../README.md)
