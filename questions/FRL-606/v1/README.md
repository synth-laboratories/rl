# Can polynomial-time improper online logistic regression achieve O(d log(BT)) regret without exponential or linear B overhead?

FRL-606 · Revision 1 · Open question · Adapted from the formulation of Jun 2012 · [FrontierRL](https://frontierrltheory.com/questions/frl-606.html)

Learning theory › Online logistic regression · Improper prediction · Regret and runtime

Improper online logistic regression achieves O(d log(BT)) regret via slow sampling over the Euclidean ball, while fast O(d²)-per-round methods still pay an extra factor of B. Can a polynomial-time algorithm achieve O(d log(BT)) regret with no polynomial dependence on B?

## Formulation

Over T rounds in ℝᵈ, an adversary presents feature vectors xₜ with ‖xₜ‖₂ ≤ 1 and binary labels yₜ in {−1, +1}. At each round t, an improper learner outputs a prediction pₜ in (0,1) (or logit ŷₜ in ℝ) and suffers logistic loss ℓ(ŷₜ, yₜ) = log(1 + exp(−yₜ ŷₜ)). Regret is measured against the best linear predictor in the Euclidean ball of radius B: Reg_T(B) = ∑_{t=1}^T ℓ(ŷₜ, yₜ) − min_{‖w‖₂≤B} ∑_{t=1}^T ℓ(⟨w,xₜ⟩, yₜ).

$$
\mathrm{Reg}_T(B)\le O\!\left(d\log(BT)\right)\qquad \text{in }\mathrm{poly}(d,\log T,\log B)\text{ time per round}.
$$

Does there exist an improper online logistic regression algorithm achieving worst-case regret O(d log(BT)) (with only logarithmic dependence on the norm bound B) in time polynomial in d and log(BT) per round (or even poly(d) independent of T)?

## What the evidence establishes

- **McMahan & Streeter · Jun 2012** · [Section 1, pp. 1–3, p. 1](<https://proceedings.mlr.press/v23/mcmahan12/mcmahan12.pdf#page=1>) — Poses eliminating the exponential e^B dependence in online logistic regression regret.
- **Foster et al. · Jul 2018** · [Theorem 1 and Section 1, pp. 1–4, p. 3](<https://proceedings.mlr.press/v75/foster18a/foster18a.pdf#page=3>) — Resolves the statistical question via improper aggregation, achieving O(d log(BT)) regret at poly(d, T) per-round computation via log-concave sampling.
- **Jézéquel et al. · Jul 2020** · [Theorem 1, p. 3, and Section 6, Conclusion, p. 11, p. 11](<https://proceedings.mlr.press/v125/jezequel20a/jezequel20a.pdf#page=11>) — Achieves O(d B log(BT)) regret in O(d²) time per round via improper surrogate Newton steps, leaving simultaneous O(d log(BT)) regret and fast poly(d) runtime open.

Proper learners restricted to linear predictors suffer Ω(min{e^B, √T}) regret. Improper learners are permitted, and the runtime must avoid the poly(T) per-round cost of log-concave sampling.

## Source

H. Brendan McMahan, Matthew Streeter · [Open Problem: Better Bounds for Online Logistic Regression](<https://proceedings.mlr.press/v23/mcmahan12/mcmahan12.pdf#page=1>) · COLT 2012 · JMLR W&CP 23 · Section 1, Open Problem, pp. 1–3.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-606) · [All questions](../../../README.md)
