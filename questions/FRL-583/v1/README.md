# Can a peer audit and its scoring rule be optimized together?

FRL-583 · Revision 1 · Open question · Adapted from the formulation of 18 Dec 2026 · [FrontierRL](https://frontierrltheory.com/questions/frl-583.html)

Optimization › Peer prediction · Costly evaluation and cheap correlated audits · Effort-cost tolerance

Two reviewers can buy a high-quality signal or use cheaper ones. A principal can compare their reports with a cheap audit signal. Can the principal efficiently design both the score and the audit to support costly evaluation?

## Formulation

Take a finite signal alphabet Ω, one costly source 0 and d ≥ 1 cheap sources in C. The input consists of rational marginals Pᵢⱼ for pairs (Xᵢ,Yⱼ), promised to come from one joint law. Xᵢ and Yᵢ are the two reviewers' signals and Zₖ is the principal's cheap signal. Swapping Xᵢ with Yᵢ for any one source, while fixing all other coordinates, preserves the law. So does swapping Yₖ with Zₖ for any one cheap source. The principal announces one symmetric score s valued in [0,1] and one distribution r over C. Each reviewer simultaneously chooses a source before seeing its signal and reports it unchanged. Only source 0 costs λ ≥ 0. The principal independently draws k from r, without disclosing it before the choices. Its signal can be correlated with the reports. Each reviewer receives the score against the peer's report minus the score against Zₖ, less the cost of the chosen source. Let A(i,j) be the expected score under Pᵢⱼ. Require A to be positive semidefinite. Let A(i,r) average A(i,k) over k from r. For each cheap i, form A(0,0) − A(0,r) + A(i,r) − max{A(i,0), A(i,i)}. The tolerance Λ(s,r) is the smallest of these margins. Write Λ* for the supremum over admissible designs.

$$
\Lambda(s,r)\ge\Lambda^*-\varepsilon
$$

Can one algorithm return an exactly admissible score and audit satisfying this bound for every input and rational ε strictly between zero and one, in time polynomial in the input bit length and 1/ε? The output may use rationals or real algebraic entries encoded by integer polynomials and rational isolating intervals. Output length counts toward the time bound.

## What the evidence establishes

- **Yu & Zhang · 18 Dec 2026** · [Section 3.1, Lemma 3.3 and Theorem 3.4, Eqs. (2)–(3), p. 5, and Appendix A, p. 5](<https://arxiv.org/pdf/2612.31719v1#page=5>) — The source identifies the exact strict cost threshold and computes an optimal audit by linear programming when the expected-score matrix is fixed.
- **Yu & Zhang · 18 Dec 2026** · [Proposition 3.6 and Theorem 3.7, p. 6, p. 6](<https://arxiv.org/pdf/2612.31719v1#page=6>) — Full-profile samples suffice to estimate the fixed-score audit optimum. With a fixed score and audit and a positive potential gap, the expected fraction of truthful source choices tends to one as time and then inverse temperature increase in the specified log-linear process.
- **Zhang et al. · Dec 2025** · [Section 4.1, Theorem 4.3 and Proposition 4.6, p. 6, p. 6](<https://proceedings.neurips.cc/paper_files/paper/2025/file/623f3d87442bd220ecab3e8a5e4dcda6-Paper-Conference.pdf#page=6>) — With a principal-observed cheap signal, conditioned correlated agreement gives information monotonicity for specified reporting classes under screening assumptions.
- **Chen & Yu · 11 Oct 2024** · [Section 3.2, Theorem 3.3, p. 9, and Section 3.3, Theorem 3.4, p. 10, p. 9](<https://arxiv.org/pdf/2107.07420v3#page=9>) — A linear program optimizes bounded proper scores for a finite family of information structures, and a fully polynomial approximation scheme covers specified further families. Payments are based on a reported posterior and the realized state.

Strong truthfulness holds at a returned design for exactly the costs with 0 ≤ λ strictly below Λ(s,r). It requires the costly-source profile to be a strict equilibrium with positive welfare strictly above every other mixed profile. The design uses one shared pointwise score, one independent audit draw and unchanged reports. Admissibility, including positive semidefiniteness, is exact even when the tolerance is approximate.

## Source

Fang-Yi Yu, Yuang Zhang · [Speakeasy: Auditing Cheap Signals in Peer Prediction](<https://arxiv.org/pdf/2612.31719v1#page=11>) · arXiv 2612.31719v1 · Section 6, second paragraph, p. 11. Sections 2–3.1, pp. 3–5, define the source-selection game and strict tolerance. Proposition 3.6 on p. 6 uses the bounded-score convention.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-583) · [All questions](../../../README.md)
