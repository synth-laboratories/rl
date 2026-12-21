# Can cubic preparation suffice to estimate the best return in a new context?

FRL-246 · Revision 1 · Open question · Posed 8 Oct 2026 · [FrontierRL](https://frontierrltheory.com/questions/frl-246.html)

Learning theory › Contextual control · Exogenous stepwise contexts · Two-stage sample complexity

A planner can run simulations before learning which initial state and context it will be asked about. The best known preparation cost grows as the fourth power of the effective horizon, while a supplied policy can already be evaluated with cubic preparation.

## Formulation

In a discounted MDP with a finite state set and finite action set, a context is drawn independently from an unknown distribution at each step and revealed before the action. The finite context set can be arbitrarily large. Rewards at each state, action and context are known and lie in [0,1]. Either oracle operation costs one call. It can draw a context or draw an independent successor from the unknown transition law at a chosen state, action and context. The learner makes at most n calls before seeing the query pair (x,z) and at most m fresh calls after seeing it, with both oracle operations allowed in either phase. Let β be 1/(1−γ) for discount γ in [1/2,1). For every fixed (x,z), estimate the optimal discounted return over deterministic stationary policies that see both state and context. The additive error must be at most ε with probability at least 11/12 over both phases.

$$
(n,m)=\bigl(\widetilde O(\beta^3/\varepsilon^2),\ \widetilde O(\beta^2/\varepsilon^2)\bigr)
$$

Are these call budgets achievable for each fixed finite number of states and actions, uniformly over the model and every accuracy ε in (0,1]? Even the logarithmic factors must be independent of the number of contexts. Fixing the state and action counts and confidence isolates the horizon dependence of the authors’ preparation question.

## What the evidence establishes

- **Pla et al. · 25 Oct 2026** · [Theorem 2, BVE, p. 7](<https://arxiv.org/pdf/2606.25170v3#page=7>) — The known optimal-value estimator uses offline cost proportional to S²Aβ⁴/ε² and query cost proportional to Aβ²/ε², up to logarithms. For a supplied policy, cubic offline and quadratic query costs already suffice at fixed S and A.
- **Pla et al. · 25 Oct 2026** · [Appendix C.1.3, Corollary 4, p. 28](<https://arxiv.org/pdf/2606.25170v3#page=28>) — For S ≥ 4 and ε below β/24, one-action examples force m ≥ c₁β²/ε² and n + Sm ≥ c₂Sβ³/ε² at the stated confidence, for universal positive constants c₁ and c₂. At fixed accuracy and near-quadratic query cost this requires cubic preparation as β grows.
- **Pla et al. · 25 Oct 2026** · [Theorem 1, p. 5](<https://arxiv.org/pdf/2606.25170v3#page=5>) — Knowing the conditional transition law allows cubic preparation with zero new oracle calls at query time.
- **Lu et al. · 3 Dec 2026** · [Theorem 5.2, p. 15](<https://arxiv.org/pdf/2610.32887v2#page=15>) — A cubic rate for one-step prediction samples estimates a Bayesian value averaged over prediction tables. Those tables reveal covered transition rows, and all other rows share an ordinary context-independent transition model.

The context can change the conditional transition law for every action. The guarantee estimates a scalar best return at a fixed state and context. Learning a policy and guaranteeing accuracy simultaneously for all query pairs are separate objectives.

## Source

Corentin Pla, Hugo Richard, Marc Abeille, Vianney Perchet · [Minimax PAC Bounds for Learning in Exogenous Contextual MDPs](<https://arxiv.org/pdf/2606.25170v3#page=8>) · arXiv 2606.25170v3 · Section 4.3, final paragraph, p. 8.

[Original formulation · October 2026 preprint v2, p. 8](<https://arxiv.org/pdf/2606.25170v2#page=8>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-246) · [All questions](../../../README.md)
