# What is the exact necessary-and-sufficient characterization and computational complexity of replicator attractors beyond local sources?

FRL-690 · Revision 1 · Open question · Adapted from the formulation of 11 Feb 2025 · [FrontierRL](https://frontierrltheory.com/questions/frl-690.html)

Optimization › Learning in games · Replicator dynamic attractors · Characterization and complexity

In February 2025, Biggar and Papadimitriou disproved the conjectured one-to-one correspondence between replicator attractors and preference-graph sink equilibria via local sources, showing that absence of local sources suffices in two-player games. Characterizing escaping weak sources, multi-player games, and polynomial-time attractor computation remains open.

## Formulation

Let Γ = (N, {S_i}_{i=1}^n, {u_i}_{i=1}^n) be a finite n-player normal-form game with mixed-strategy polytope Δ = ∏_i Δ(S_i). The continuous-time replicator dynamic obeys ẋ_{i,s} = x_{i,s}(u_i(s, x_{−i}) − u_i(x)). Its topological long-run outcomes are the Conley sink chain components (attractors) of the flow. The preference (response) graph G(Γ) has vertices ∏_i S_i with directed edge p → p' whenever p, p' differ in one player i with u_i(p') strictly greater than u_i(p); its sink strongly connected components are the sink equilibria of Γ.

$$
\dot{x}_{i,s}=x_{i,s}\bigl(u_i(s,x_{-i})-u_i(x)\bigr),\qquad \{\text{Conley sink chain components}\}\ \leftrightarrow\ \{\text{sink equilibria of }\mathcal{G}(\Gamma)\}.
$$

First, give an exact necessary and sufficient combinatorial or payoff characterization of when the Conley attractors of the replicator dynamic stand in one-to-one correspondence with sink equilibria—and more generally characterize all replicator attractors when weak local sources exist and when n ≥ 3 players interact. Second, determine whether computing the combinatorial structure of a game's replicator attractors (in particular, deciding if a weak local source in a two-player sink equilibrium is escaping) is polynomial-time solvable or computationally hard.

## What the evidence establishes

- **Biggar & Shames · 30 Sept 2022** · [Section 1, pp. 5–6, and Section 4, Theorem 4.1, p. 10, p. 10](<https://arxiv.org/pdf/2209.15230v1#page=10>) — Proves existence of replicator sink chain components containing sink equilibria in every finite game and conjectures a universal one-to-one correspondence.
- **Biggar & Shames · 1 Feb 2023** · [Section 5, Theorem 5.1, p. 14, and Section 7, Conjecture 7.1, p. 19, p. 14](<https://arxiv.org/pdf/2302.00253v1#page=14>) — Proves that every two-player zero-sum game has a unique, purely ordinal replicator attractor determined by its step-shaped sink component.
- **Biggar & Papadimitriou · 11 Feb 2025** · [Section 2, Theorem 2.3, p. 7, Section 3, Theorem 3.3, p. 13, and Section 5, pp. 19–20, p. 19](<https://arxiv.org/pdf/2502.07975v1#page=19>) — Refutes the universal one-to-one correspondence via local sources, proves no local sources suffices in two-player games, and poses exact characterization of escaping weak sources, n ≥ 3 games, and polynomial-time attractor computation as open.

Special-case correspondences for two-player zero-sum games, preference-potential games, or games with no local sources do not resolve games containing weak local sources or three-or-more-player games.

## Source

Oliver Biggar, Christos Papadimitriou · [Sink equilibria and the attractors of learning in games](<https://arxiv.org/pdf/2502.07975v1#page=19>) · arXiv 2502.07975v1 · Section 2, Theorem 2.3, p. 7, Section 3, Theorem 3.3, p. 13, and Section 5, Open Problems, pp. 19–20.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-690) · [All questions](../../../README.md)
