# Does two-step feature-primed least squares achieve O(k log d) online regret for k-sparse linear regression?

FRL-611 · Revision 1 · Conjecture · Adapted from the formulation of Jul 2023 · [FrontierRL](https://frontierrltheory.com/questions/frl-611.html)

Learning theory › Online linear regression · Sparse linear concepts · Square-loss regret

Online multiplicative updates learn k-sparse d-dimensional linear functions with O(k log d) square-loss regret, whereas ordinary linear least squares pays Ω(d). Warmuth and Amid conjecture that priming features once by the least-squares weights and refitting achieves O(k log d) regret in closed form.

## Formulation

Consider noiseless online linear regression over instances xₜ in [−1,1]^d with labels yₜ = ⟨u, xₜ⟩ where u in ℝ^d is k-sparse (at most k nonzero entries, ‖u‖₁ ≤ 1). At round t, the two-step primed least-squares algorithm computes the minimum-norm least-squares weight wₜ on past data {(xₛ,yₛ)}_{s preceding t}, forms primed features x̃ₛ = wₜ ⊙ xₛ (entrywise product), computes the minimum-norm least-squares vector vₜ on {(x̃ₛ,yₛ)}_{s preceding t}, and predicts ŷₜ = ⟨vₜ, wₜ ⊙ xₜ⟩ (regularized with ridge positive λ as specified in the paper).

$$
\sum_{t=1}^T \left(\widehat{y}_t - \langle u, x_t\rangle\right)^2 \;\le\; O\!\left(k\log d\right).
$$

Prove or disprove Warmuth and Amid's conjecture that two-step feature-primed least squares achieves O(k log d) cumulative square-loss regret (or sample complexity) on k-sparse linear concepts over isotropic/random Gaussian or adversarial feature sequences, beating the Ω(d) bound of unprimed least squares.

## What the evidence establishes

- **Warmuth & Amid · Jul 2023** · [Sections 1–3, pp. 1–5, p. 1](<https://proceedings.mlr.press/v195/warmuth23a/warmuth23a.pdf#page=1>) — Introduces two-step feature-primed least squares, demonstrates empirically O(k log d) sample complexity matching EG±, and poses proving this guarantee as a COLT open problem.

The algorithm is restricted to closed-form linear-algebraic updates via feature priming rather than iterative mirror descent or Exponentiated Gradient. Both the i.i.d. Gaussian design version and the worst-case online sequence version are posed in the source.

## Source

Manfred K. Warmuth, Ehsan Amid · [Open Problem: Learning Sparse Linear Concepts by Priming the Features](<https://proceedings.mlr.press/v195/warmuth23a/warmuth23a.pdf#page=1>) · COLT 2023 · PMLR 195 · Section 1, p. 1, and Section 3, Open Problem, pp. 3–5.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-611) · [All questions](../../../README.md)
