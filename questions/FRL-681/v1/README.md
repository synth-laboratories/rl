# Does every fair-division instance with n ≥ 4 additive agents and indivisible goods admit a complete EFX allocation?

FRL-681 · Revision 1 · Open question · Adapted from the formulation of 15 Jul 2017 · [FrontierRL](https://frontierrltheory.com/questions/frl-681.html)

Planning › Discrete fair division · Additive indivisible goods · Complete EFX existence

Complete envy-free up to any good (EFX) allocations exist for three additive agents, and August 2026 machine-verified reductions reached four agents with up to nine goods, while EFX was disproved for additive chores in June 2026. Whether complete EFX allocations always exist for four or more additive agents over goods remains open.

## Formulation

Let N = {1, …, n} be n agents and M = {g_1, …, g_m} be m indivisible goods, where each agent i has a nonnegative additive valuation v_i(S) = ∑_{g in S} v_i({g}). A complete allocation is a partition X = (X_1, …, X_n) of all m goods. The allocation X is envy-free up to any good (EFX) if for all i, j in N and every good g in X_j with v_i({g}) strictly positive (or every g in X_j for strong EFX0), v_i(X_i) ≥ v_i(X_j \ {g}).

$$
\bigsqcup_{i=1}^{n} X_i = M,\qquad v_i(X_i) \ge v_i(X_j \setminus \{g\})\quad \forall\,i,j\in[n],\ \forall\,g\in X_j.
$$

Does every fair-division instance with n = 4—and more generally arbitrary n ≥ 4—agents with nonnegative additive valuations over m indivisible goods admit a complete EFX allocation with zero unallocated goods? If not, what is the smallest (n, m) counterexample?

## What the evidence establishes

- **Plaut & Roughgarden · 15 Jul 2017** · [Section 1, p. 2, Table 1, p. 3, and Section 4, Theorem 4.2, p. 15, p. 2](<https://arxiv.org/pdf/1707.04769v1#page=2>) — Proves EFX existence for two agents and for identical general valuations via leximin++, posing universal EFX existence for n ≥ 3 additive agents as an open question.
- **Chaudhury et al. · 12 Feb 2020** · [Section 1, Theorem, pp. 2–3, and Section 5, Theorem 21, p. 21, p. 2](<https://arxiv.org/pdf/2002.05119v1#page=2>) — Proves complete EFX allocations always exist for three additive agents while falsifying EFX-monotonicity and leaving n ≥ 4 open.
- **Berger et al. · 21 Feb 2021** · [Section 1, Theorem 1, p. 3, p. 3](<https://arxiv.org/pdf/2102.10654v1#page=3>) — Establishes EFX allocations with at most one unallocated charity good for four additive agents and highlights allocating the final good as the immediate open problem.
- **Ashuri et al. · 29 Nov 2024** · [Abstract, p. 1, and Section 1, p. 2, p. 2](<https://arxiv.org/pdf/2412.00254v1#page=2>) — Proves complete EF2X allocations exist for four agents with cancelable valuations while noting complete EFX for four additive agents remains open.
- **He & Tao · 7 Jun 2026** · [Section 3, Theorem 1, p. 4, and Section 6, Open Problems, p. 26, p. 4](<https://arxiv.org/pdf/2606.08872v1#page=4>) — Disproves EFX existence for indivisible additive chores for every n ≥ 4 even with tri-valued costs, sharpening the contrast with additive goods.
- **Alkassar et al. · 9 Aug 2026** · [Abstract, p. 1, and Section 2, Theorem 1, p. 2, p. 2](<https://arxiv.org/pdf/2608.08590v1#page=2>) — Proves complete strong EFX0 allocations exist for four additive agents and up to nine goods via reduction lemmas and machine-verified certificates, leaving m ≥ 10 and general n ≥ 4 open.

Partial EFX allocations leaving unallocated charity goods, relaxations such as EF2X or multiplicative approximate EFX, restricted valuation types, and nonexistence results for indivisible chores do not settle complete EFX for additive goods with n ≥ 4.

## Source

Benjamin Plaut, Tim Roughgarden · [Almost Envy-Freeness with General Valuations](<https://arxiv.org/pdf/1707.04769v1#page=2>) · arXiv 1707.04769v1 · Section 1, p. 2, and Table 1, p. 3.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-681) · [All questions](../../../README.md)
