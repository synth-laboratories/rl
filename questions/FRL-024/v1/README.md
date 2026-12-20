# Do tied optimal actions prevent convergence of the modified actor?

FRL-024 · Revision 1 · Conjecture · Posed 15 Feb 2022 · [FrontierRL](https://frontierrltheory.com/questions/frl-024.html)

Optimization › Policy improvement · Modified cross-entropy · Action values

A policy update favors a current best action. Does the action-value function still converge to the optimum when several actions are equally good?

## Formulation

Use a finite discounted MDP with m ≥ 2 actions, finite initial logits and a tabular softmax policy. Evaluate its action values exactly. At each state choose one maximizing action g. Add u to its logit and subtract u/(m − 1) from every other logit. Use nonnegative weights ηₜdₜ(s) whose sum over time diverges at each state.

$$
u_t(s)=\eta_t d_t(s)\left(1-\pi_t(g\mid s)\right)
$$

Does the sufficient condition in Theorem 3 still guarantee convergence of the current action values to Q⋆ when optimal policies need not be unique? Specify how to handle ties among greedy actions. This is the sufficiency part of the authors’ conjecture.

## What the evidence establishes

- **Laroche & Tachet des Combes · Mar 2022** · [Equations (12)–(13) and Proposition 2, p. 3](<https://proceedings.mlr.press/v151/laroche22a/laroche22a.pdf#page=3>) — The modified update improves values monotonically under exact evaluation. Theorem 3 uses a unique optimal policy for the optimality conclusion.
- **Laroche & Tachet des Combes · Mar 2022** · [Appendix A.2 · after equation (56), p. 15](<https://proceedings.mlr.press/v151/laroche22a/laroche22a.pdf#page=15>) — The proof identifies the difficulty when the selected action can change among tied maximizers. The duplicated-action experiment in §4.2 is empirical evidence.
- **Laroche & Tachet des Combes · 15 Feb 2022** · [§3.1 after Theorem 3, p. 4](<https://arxiv.org/pdf/2202.07496v1#page=4>) — The first preprint already conjectures that the uniqueness assumption can be removed.

Convergence of the action values and convergence of the entire policy vector are different claims. The ordinary cross-entropy update in equation (11) also follows a different rule.

## Source

Romain Laroche, Rémi Tachet des Combes · [Beyond the Policy Gradient Theorem for Efficient Policy Updates in Actor-Critic Algorithms](<https://proceedings.mlr.press/v151/laroche22a/laroche22a.pdf#page=4>) · AISTATS · PMLR 151 · §3.1 · conjecture after Theorem 3, p. 4.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-024) · [All questions](../../../README.md)
