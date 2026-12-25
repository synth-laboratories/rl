# Do Glauber and Swendsen–Wang dynamics for the critical q = 4 two-dimensional Potts and random-cluster models mix in polynomial time?

FRL-682 · Revision 1 · Conjecture · Adapted from the formulation of 7 Jul 2016 · [FrontierRL](https://frontierrltheory.com/questions/frl-682.html)

Markov chains › Statistical physics MCMC · Critical 2D Potts and FK models · Polynomial mixing at q = 4

On the critical two-dimensional torus (Z/nZ)^2, Glauber and Swendsen–Wang dynamics mix polynomially for q in {2, 3} and exponentially slowly for q ≥ 5, while at the continuous-transition boundary q = 4 only quasi-polynomial n^{O(log n)} bounds are known. Proving polynomial mixing at q = 4—and for all critical 2D FK models with q in (1, 4]—remains open.

## Formulation

Let Λ_n = (Z/nZ)^2 be the n × n two-dimensional discrete torus. Consider the ferromagnetic q-state Potts measure μ_{Λ_n, β_c, q}(σ) proportional to exp(β_c(q) ∑_{{u,v} in E} 1{σ_u = σ_v}) at the self-dual critical inverse temperature β_c(q) = log(1 + √q), together with its coupled Fortuin–Kasteleyn (FK) random-cluster measure π_{Λ_n, p_c, q}(ω) proportional to p_c^{|ω|}(1 − p_c)^{|E| − |ω|} q^{κ(ω)} at p_c(q) = √q/(1 + √q). Let gap^{-1} and t_mix denote the inverse spectral gap and total-variation mixing time of heat-bath Glauber dynamics and Swendsen–Wang cluster dynamics.

$$
q=4,\ \beta_c(4)=\log 3\ \Longrightarrow\ t_{\mathrm{mix}}^{\mathrm{Glauber}}(\Lambda_n,4),\ t_{\mathrm{mix}}^{\mathrm{SW}}(\Lambda_n,4) \le n^{O(1)}\quad \text{vs.\ known }n^{O(\log n)}.
$$

Do heat-bath Glauber dynamics and Swendsen–Wang dynamics for the critical 4-state Potts model on the two-dimensional torus (Z/nZ)^2 mix in polynomial time n^{O(1)}, closing the gap from the known quasi-polynomial n^{O(log n)} upper bound? More generally, does critical 2D random-cluster Glauber dynamics mix polynomially for every real q in (1, 4], and what are the sharp dynamical critical exponents?

## What the evidence establishes

- **Gheissari & Lubetzky · 7 Jul 2016** · [Section 1, Theorems 1–3, pp. 3–4, and Section 1.1, p. 6, p. 3](<https://arxiv.org/pdf/1607.02182v1#page=3>) — Proves polynomial mixing for critical 2D Potts at q = 3, quasi-polynomial n^{O(log n)} mixing at q = 4, and exponential slowdown for large q on the torus, leaving polynomial mixing at q = 4 and exact critical exponents open.
- **Gheissari & Lubetzky · 3 Nov 2016** · [Abstract, p. 1, and Section 1, Theorem 1, pp. 2–3, p. 2](<https://arxiv.org/pdf/1611.01147v1#page=2>) — Establishes quasi-polynomial n^{O(log n)} mixing of critical 2D Fortuin–Kasteleyn random-cluster Glauber dynamics on (Z/nZ)^2 for all q in (1, 4], noting power-law mixing remains open.
- **Blanca & Song · 28 Jul 2025** · [Section 1, Theorem 1.1, p. 3, p. 3](<https://arxiv.org/pdf/2507.20482v1#page=3>) — Establishes sharp total-variation cutoff for mean-field Swendsen–Wang dynamics on the complete graph for β strictly above q, highlighting the contrast with 2D critical slowdown.
- **Blanca et al. · 30 Oct 2026** · [Section 1, Theorems 1.1–1.3, pp. 3–5, p. 3](<https://arxiv.org/pdf/2610.42059v1#page=3>) — Proves rapid mixing of Potts Glauber dynamics throughout the high-temperature uniqueness regime on bounded-degree graphs and lattices while leaving the critical point β_c(q) unresolved.

Polynomial mixing for q in {2, 3}, exponential slowdown for q ≥ 5, high-temperature uniqueness bounds away from β_c, and mean-field complete-graph Swendsen–Wang cutoff do not resolve the critical q = 4 two-dimensional lattice.

## Source

Reza Gheissari, Eyal Lubetzky · [Mixing times of critical 2D Potts models](<https://arxiv.org/pdf/1607.02182v1#page=3>) · arXiv 1607.02182v1 · Section 1, Theorems 1–3, pp. 3–4, and p. 6.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-682) · [All questions](../../../README.md)
