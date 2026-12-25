# Are Pareto optimality, pairwise majority consistency, and ranking separability simultaneously achievable by a linear social choice rule for RLHF?

FRL-755 · Revision 1 · Open question · Adapted from the formulation of 23 May 2024 · [FrontierRL](https://frontierrltheory.com/questions/frl-755.html)

Learning theory › Axiomatic linear social choice for RLHF · Linearly realizable ranking aggregation over feature-embedded alternatives · Simultaneous Pareto optimality, pairwise majority consistency and separability

Standard Bradley–Terry RLHF violates both Pareto optimality (PO) and pairwise majority consistency (PMC), and every linear rank aggregation rule constructed so far sacrifices at least one of PO, PMC, or ranking separability. Whether an Arrow/Young-style impossibility governs linear social choice—or a rule satisfies all three axioms—remains open.

## Formulation

Let C be a finite set of m alternatives with feature map φ : C → ℝ^d, and let F(φ) ⊆ L(C) be the set of strict rankings linearly realizable as r_θ(c) = θ^T φ(c). A linear rank aggregation rule f maps finite voter profiles π = (σ_1, ..., σ_n) in F(φ)^n to a feasible ranking f(π) in F(φ). Consider Pareto Optimality (unanimous a ≻ b implies a ≻_{f(π)} b), Pairwise Majority Consistency (a feasible majority ranking σ* is always output), and Ranking Separability (f(π_1) = f(π_2) = σ implies f(π_1 + π_2) = σ).

$$
\exists\,f:\bigcup_{n\ge 1}\mathcal{F}(\varphi)^n\to\mathcal{F}(\varphi)\ \text{s.t.}\ f\models(\mathrm{PO}\wedge\mathrm{PMC}\wedge\mathrm{Separability})\ \forall d\ge 2,\ \varphi.
$$

Does there exist a linear rank aggregation rule f over F(φ) satisfying PO, PMC, and Ranking Separability simultaneously for all dimensions d ≥ 2 and embeddings φ (and likewise replacing PMC with Majority Consistency, or restricting to polynomial-time rules), or is there an impossibility theorem forbidding their combination?

## What the evidence establishes

- **Siththaranjan et al. · 17 Apr 2024** · [Section 3, Theorem 3.1, pp. 4–6, p. 4](<https://arxiv.org/pdf/2312.08358v2#page=4>) — Proves that standard Bradley–Terry preference learning under heterogeneous voters implicitly aggregates utilities via Borda count, violating Condorcet and pairwise majority consistency.
- **Conitzer et al. · 4 Jun 2024** · [Sections 3–4, pp. 3–7, p. 3](<https://arxiv.org/pdf/2404.10271v2#page=3>) — Frames axiomatic social choice as a foundational design framework for aggregating diverse human preferences in AI alignment.
- **Ge et al. · 7 Nov 2024** · [Theorems 3.1–3.7 and 4.3, pp. 4–8, Section 5, pp. 9–10, and Appendix C, pp. 18–21, p. 9](<https://arxiv.org/pdf/2405.14758v2#page=9>) — Introduces linear social choice for RLHF, proves BTL and C1 rules fail PO, shows LCPO fails Separability while Linear Kemeny fails PO, and poses the joint compatibility of PO, PMC, and Separability as open.

Unconstrained social choice theorems over all rankings L(C) (such as Young's characterization of Kemeny), rules that drop at least one of PO, PMC, or Separability (LCPO, Linear Kemeny, Linear Kemeny subject to PO, Leximax Plurality), or dataset-balance sufficient conditions do not resolve general axiomatic compatibility.

## Source

Luise Ge, Daniel Halpern, Evi Micha, Ariel D. Procaccia, Itai Shapira, Yevgeniy Vorobeychik, Junlin Wu · [Axioms for AI Alignment from Human Feedback](<https://arxiv.org/pdf/2405.14758v2#page=9>) · NeurIPS 2024 · arXiv 2405.14758v2 · Section 5, pp. 9–10, and Appendix C, Theorems C.2–C.6, pp. 18–21.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-755) · [All questions](../../../README.md)
