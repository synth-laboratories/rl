# For fixed q ≥ 5 communities in the sparse symmetric Stochastic Block Model below the Kesten–Stigum threshold, is weak recovery hard under standard assumptions or solvable in polynomial time?

FRL-697 · Revision 1 · Conjecture · Adapted from the formulation of 29 Mar 2017 · [FrontierRL](https://frontierrltheory.com/questions/frl-697.html)

Learning theory › Community detection · Sparse symmetric q ≥ 5 stochastic block model · Polynomial-time weak recovery threshold

While motif-counting algorithms broke the Kesten–Stigum bound when q ≫ √n and extended low-degree hardness rules out low-degree polynomials below d λ^2 = 1 for constant q ≥ 5, establishing polynomial-time hardness from standard cryptographic or planted assumptions—or finding a sub-threshold polynomial-time algorithm—remains open.

## Formulation

Draw a sparse symmetric Stochastic Block Model graph G ~ SBM(n, q, a/n, b/n) on n vertices with uniform balanced labels σ* in [q]^n, fixed constant q ≥ 5, intra-community edge probability a/n, and inter-community probability b/n (with a strictly above b ≥ 0). Set average degree d = (a + (q − 1)b)/q and second eigenvalue λ = (a − b)/(a + (q − 1)b), so the Kesten–Stigum signal-to-noise ratio is SNR = d λ^2 = (a − b)^2 / (q(a + (q − 1)b)). In the sub-threshold window with d λ^2 strictly between c_IT(q) and 1, weak recovery (overlap strictly above 1/q with probability 1 − o(1)) is information-theoretically possible.

$$
c_{\mathrm{IT}}(q)\ <\ d\lambda^2=\frac{(a-b)^2}{q\bigl(a+(q-1)b\bigr)}\ <\ 1,\qquad q\ge 5\text{ constant}.
$$

For fixed constant q ≥ 5 strictly inside the information-theoretically solvable sub-Kesten–Stigum regime with d λ^2 strictly between c_IT(q) and 1, does any polynomial-time algorithm achieve weak community recovery? Conversely, can polynomial-time weak recovery below d λ^2 = 1 be proved intractable via a rigorous average-case reduction from a standard planted or cryptographic assumption without invoking the unproven low-degree conjecture?

## What the evidence establishes

- **Abbe · 29 Mar 2017** · [Section 1, p. 9, Section 3.3, p. 27, and Section 8, p. 67, p. 67](<https://arxiv.org/pdf/1703.10146v1#page=67>) — Surveys weak-recovery achievability above the Kesten–Stigum threshold and formulates the computational-statistical gap below d λ^2 = 1 for q ≥ 5 as a flagship open problem.
- **Ding et al. · 20 Feb 2025** · [Section 1, Conjecture 1.3, pp. 4–5, p. 5](<https://arxiv.org/pdf/2502.15024v1#page=5>) — Proves that the extended low-degree conjecture rules out polynomial-time weak recovery below the Kesten–Stigum threshold for constant q, leaving hardness under standard assumptions open.
- **Chin et al. · 4 Mar 2025** · [Section 1.1, Theorems 1.2–1.4, pp. 4–5, and p. 7, p. 5](<https://arxiv.org/pdf/2503.03047v1#page=5>) — Proves polynomial-time weak recovery strictly below Kesten–Stigum when q ≫ √n via non-backtracking cycles while establishing low-degree hardness below Kesten–Stigum for q ≪ √n.
- **Carpentier et al. · 26 Nov 2025** · [Section 1, p. 1, and Section 3, Theorem 3.3, p. 7, p. 7](<https://arxiv.org/pdf/2511.21526v1#page=7>) — Completes the motif-counting recovery phase transition for q ≥ √n communities while noting that below-KS computational hardness for smaller q remains tied to low-degree heuristics.
- **Ghandali · 6 Oct 2026** · [Section 4, Theorems 4.2–4.5, pp. 10–11, p. 11](<https://arxiv.org/pdf/2610.08872v1#page=11>) — Establishes worst-case minimax, Fisher-information, and belief-propagation characterizations of the q ≥ 5 sub-Kesten–Stigum hard window without resolving general polynomial-time reductions.

Low-degree polynomial lower bounds, statistical-query or belief-propagation obstructions, and sub-threshold algorithms requiring diverging community counts q ≫ √n do not settle general polynomial-time complexity for fixed constant q ≥ 5.

## Source

Emmanuel Abbe · [Community detection and stochastic block models: recent developments](<https://arxiv.org/pdf/1703.10146v1#page=67>) · arXiv 1703.10146v1 · Section 1, p. 9, and Section 8, Open problems, p. 67.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-697) · [All questions](../../../README.md)
