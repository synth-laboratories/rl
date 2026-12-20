# Can a greedy update after repeated excursions ever hurt the baseline?

FRL-030 · Revision 1 · Open question · Posed 9 Nov 2026 · [FrontierRL](https://frontierrltheory.com/questions/frl-030.html)

Optimization › Policy improvement · Discounted MDP · Statewise value

A learner switches between a baseline and a locally better policy. The switches preserve the baseline value guarantee. Does acting greedily on that prediction preserve it too?

## Formulation

Take a finite discounted MDP with real rewards, discount γ in [0, 1) and stationary, possibly randomized policies μ and π. Assume Tπ vμ ≥ vμ in every state, where Tπ is one step of Bellman evaluation. Fix β in [0,1] and λ strictly between zero and one. Start with mode one just before time zero. Before each action, enter mode one with probability β after one and (1 − λ)β after zero. Use π in mode one and μ in mode zero. Write u for the exact discounted value from each state with that initialization.

$$
T_g u=\max_a T_a u\quad\Longrightarrow\quad v_g\ge v_\mu
$$

Must every deterministic stationary policy g greedy for u have at least the baseline value at every state? Tₐ uses action a for one step, and the maximum is pointwise. This is the weak improvement part of Theorem 3.6 for repeated excursions.

## What the evidence establishes

- **He et al. · 9 Nov 2026** · [Appendix C, proof of Theorem 3.6, p. 18](<https://arxiv.org/pdf/2611.13275v1#page=18>) — The proof that the switching policy itself dominates μ allows general λ. The next step, passing to an ordinary greedy policy, specializes to a single excursion.
- **He et al. · 9 Nov 2026** · [Proposition C.2, p. 19](<https://arxiv.org/pdf/2611.13275v1#page=19>) — A three-state example invalidates a sufficient condition for the proof. In that example the greedy policy still improves on μ.
- **Thakoor et al. · 17 Jun 2022** · [Theorem 4.2, p. 4](<https://arxiv.org/pdf/2206.08736v1#page=4>) — Geometric policy composition gives a guarantee when acting greedily with respect to a pointwise maximum of action values over a family closed under taking suffixes. That construction uses different input values.

The authors ask about extending Theorems 3.6 and 3.7. We isolate the weak guarantee for a single greedy update with exact values. Strict improvement, convergence under iteration and value estimation from data are separate claims.

## Source

Jiamin He, Mark Rowland, Zhaohan Daniel Guo, Hado van Hasselt, Diana Borsa · [Off-policy Learning with Excursion Policies](<https://arxiv.org/pdf/2611.13275v1#page=5>) · arXiv 2611.13275v1 · §3.3, after Theorems 3.6 and 3.7, p. 5.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-030) · [All questions](../../../README.md)
