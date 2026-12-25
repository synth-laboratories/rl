# Are Xiao's strong gradient-mapping domination and the proximal Polyak–Łojasiewicz condition mutually equivalent, and what quantitative gradient dominance holds in finite-horizon MDPs?

FRL-821 · Revision 1 · Conjecture · Adapted from the formulation of 19 Jan 2022 · [FrontierRL](https://frontierrltheory.com/questions/frl-821.html)

Optimization › Gradient-mapping dominance and finite-horizon PG · Composite non-convex policy optimization and finite-horizon non-stationary MDPs · Equivalence of strong gradient-mapping domination with proximal-PL and finite-horizon dominance

In composite non-convex optimization arising from direct-parameterization policy gradients, Karimi–Nutini–Schmidt's proximal-PL condition and Xiao's strong gradient-mapping domination take alternating pairs in a four-term interlacing chain, so neither implication is immediate. Xiao conjectures that the two conditions imply each other, while Bhandari and Russo leave quantitative finite-horizon gradient dominance open.

## Formulation

Consider min_x F(x) = f(x) + Ψ(x) with L-smooth non-convex f and proper closed convex Ψ (such as the policy-simplex indicator in direct-parameterization PG and PMD). Define x^+ = argmin_y {⟨∇f(x), y − x⟩ + (L/2)‖y − x‖_2^2 + Ψ(y)}, gradient mapping G_L(x) = L(x − x^+), and proximal-PL functional D_L(x) = −2L min_y {⟨∇f(x), y − x⟩ + (L/2)‖y − x‖_2^2 + Ψ(y) − Ψ(x)}. They satisfy the interlacing chain (1/2) D_L(x) ≥ (1/2)‖G_L(x)‖_2^2 and F(x) − F* ≥ F(x^+) − F*. In horizon-H MDPs with non-stationary policies π = (π_0, …, π_{H−1}), policy completeness rules out spurious stationary points without giving a quantitative dominance inequality.

$$
\bigl(\tfrac{1}{2}\mathcal{D}_L(x)\ge\mu_{\mathrm{PL}}(F(x)-F^*)\bigr)\Longleftrightarrow\bigl(\tfrac{1}{2}\|G_L(x)\|_2^2\ge\mu_{\mathrm{GM}}(F(x^+)-F^*)\bigr).
$$

For general L-smooth f and proper closed convex Ψ, are proximal-PL (equivalently KL with exponent 1/2) and Xiao's strong gradient-mapping domination (1/2)‖G_L(x)‖_2^2 ≥ μ_GM (F(x^+) − F*) mutually equivalent up to constants depending on L, or does a composite non-convex function separate them? In parallel, what quantitative finite-horizon variational gradient-dominance inequality governs non-stationary policy classes Π = Π_0 × ⋯ × Π_{H−1}?

## What the evidence establishes

- **Agarwal et al. · Feb 2021** · [Lemma 4.1, p. 14, p. 14](<https://jmlr.org/papers/volume22/19-736/19-736.pdf#page=14>) — Establishes variational gradient dominance for tabular infinite-horizon discounted MDPs, showing how performance-difference bounds replace convexity in policy gradient analysis.
- **Xiao · 6 Mar 2022** · [Theorem 8, Definition 16, Section 6, p. 30, and Appendix A.2, pp. 31–32, p. 32](<https://arxiv.org/pdf/2201.07443v2#page=32>) — Introduces weak and strong gradient-mapping domination for projected PG and PMD, proves linear convergence under strong domination, and explicitly conjectures mutual equivalence with proximal-PL.
- **Bhandari & Russo · 20 Jun 2022** · [Section 4, Theorem 3, p. 18, p. 18](<https://arxiv.org/pdf/1906.01786v3#page=18>) — Proves that all stationary points are globally optimal in finite-horizon MDPs under policy completeness while explicitly leaving a quantitative finite-horizon gradient-dominance condition for future work.

Equivalence of proximal-PL and KL-1/2 (Karimi et al.), discounted tabular weak gradient-mapping bounds, or qualitative stationary-point global optimality in finite-horizon MDPs without quantitative dominance constants do not settle Xiao's conjecture or quantitative finite-horizon gradient dominance.

## Source

Lin Xiao · [On the Convergence Rates of Policy Gradient Methods](<https://arxiv.org/pdf/2201.07443v2#page=32>) · JMLR 2022 · arXiv 2201.07443v2 · Section 6, p. 30, and Appendix A.2, Definition 16 and Equations (75)–(77), pp. 31–32, p. 32.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-821) · [All questions](../../../README.md)
