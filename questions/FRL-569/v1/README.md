# Can we find the nearest change to a Pareto set efficiently?

FRL-569 · Revision 1 · Open question · Adapted from the formulation of 18 Apr 2024 · [FrontierRL](https://frontierrltheory.com/questions/frl-569.html)

Exploration › Pareto identification · Gaussian vector rewards · Arithmetic operations

An experiment can measure several objectives at once. Computing the nearest model with a different set of undominated choices helps decide what to sample next. Can the power of the arm count in the running time stay fixed as the number of objectives grows?

## Formulation

There are K≥2 arms. A pull of arm i returns a d-dimensional Gaussian vector with mean μᵢ and identity covariance, with d≥1. The computation takes the full matrix μ of real means and positive weights wᵢ summing to one as inputs. For any matrix x, let P(x) contain each index i for which no distinct j matches or exceeds xᵢ in every coordinate and exceeds it in at least one. Equal maximal rows all keep their indices. Let A(μ) be all real K-by-d matrices λ with P(λ) different from P(μ).

$$
V_w(\mu)=\inf_{\lambda\in A(\mu)}\frac12\sum_{i=1}^{K}w_i\lVert\mu_i-\lambda_i\rVert_2^2.
$$

Can a single algorithm compute this value exactly and return a matrix in the closure of A(μ) attaining it, in at most f(d)Kᶜ real arithmetic operations and comparisons? Here f is a finite computable function and c is a universal constant.

## What the evidence establishes

- **Crépon et al. · 18 Apr 2024** · [Theorem 1, p. 4, and Appendix D, pp. 15–18, p. 4](<https://proceedings.mlr.press/v238/crepon24a/crepon24a.pdf#page=4>) — With p maximal arms, Theorem 1 states an operation bound of order (K(p+d)+d³p) times the binomial coefficient choosing d−1 from p+d−1. Its degree in K grows with d when p grows proportionally to K. The paper also gives a faster two-objective procedure.
- **Crépon et al. · 18 Apr 2024** · [Appendix C, pp. 14–15, final cycle argument, p. 15](<https://proceedings.mlr.press/v238/crepon24a/crepon24a.pdf#page=15>) — The count of feasible assignments needs care with ties. Reversing the sign of a nonnegative cycle weight gives a strictly negative weight only if the original weight is positive. A zero-weight cycle is not excluded by the stated test.
- **Kone et al. · May 2025** · [Section 3, p. 5, posterior stopping and computational cost, p. 5](<https://raw.githubusercontent.com/mlresearch/v258/main/assets/kone25a/kone25a.pdf#page=5>) — The method samples a model that changes the answer. The first such draw approximates a best response. It does not return an exact minimizer for every set of input weights.
- **Koné et al. · 9 Jun 2025** · [Appendix B.3, Lemma B.5 and equations (12)–(13), pp. 14–16, p. 15](<https://arxiv.org/pdf/2506.08127v1#page=15>) — For linearly constrained choices, the algorithm enumerates assignments to add an arm to the Pareto set. The polynomial degree still depends on the number of objectives.
- **Das et al. · 22 Aug 2025** · [Sections 3.1–3.3, equations (3)–(5), pp. 5–6, and Appendix B.3, p. 6](<https://arxiv.org/pdf/2508.16487v1#page=6>) — FraPPE reports a faster optimization for preference cones. Equation (5) uses scalar projections of the reward laws and neighboring policies. An exact minimizer of the full weighted squared distance over changes to the entire Pareto set is a different output.
- **Xue et al. · 13 Oct 2026** · [Equation (13) and Theorem 2, p. 9, p. 9](<https://arxiv.org/pdf/2610.18577v1#page=9>) — Order-Aware Track-and-Stop attains an asymptotic sample bound under its stated assumptions. Its stopping statistic still includes an infimum over alternatives. The sample bound leaves the cost of evaluating that infimum separate.

This asks about the inner minimization at supplied weights. Positive weights, the tie rule on all real inputs, exact arithmetic and attainment in the closure specify this version. An answer-changing set can be open at its nearest boundary. Maximizing over weights, returning only an approximation or giving a sample bound for the learning algorithm are separate tasks.

## Source

Élise Crépon, Aurélien Garivier, Wouter M. Koolen · [Sequential learning of the Pareto front for multi-objective bandits](<https://proceedings.mlr.press/v238/crepon24a/crepon24a.pdf#page=9>) · AISTATS 2024 proceedings, PMLR 238 · Section 5, p. 9, printed p. 3591, question about the degree in K. Section 1.2 and equations (1)–(3), pp. 2–3, p. 9.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-569) · [All questions](../../../README.md)
