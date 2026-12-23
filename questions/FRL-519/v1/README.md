# Can actions that only tie for best make contextual learning efficient?

FRL-519 · Revision 1 · Conjecture · Adapted from the formulation of 14 Oct 2026 · [FrontierRL](https://frontierrltheory.com/questions/frl-519.html)

Exploration › Partial monitoring · Contextual decisions under hidden loss · High-probability contextual regret

A costly action can reveal information even if it is never uniquely optimal. Can an efficient learning rule use such actions when feedback consists only of symbols and the best action varies with context?

## Formulation

There are k actions and d outcomes, with a known loss table in [0,1], distinct loss rows, and a known feedback-symbol table. Each round reveals a context xₜ, chosen using the past. An outcome has conditional law q*(xₜ), with q* in the supplied model class. The learner incurs the loss of its chosen action and sees only that action’s symbol. An action’s optimality cell is the set of outcome laws under which it minimizes mean loss. Two full-dimensional cells are neighbors if they meet on a face of dimension d−2. Assume global observability and that for each neighboring pair its loss difference can be written, on every outcome, as a sum of functions of the symbols from actions optimal on the entire shared face. Some of those actions can have lower-dimensional cells. An online estimation oracle uses past symbols, actions and contexts to predict an outcome law in the convex hull of the model class. Let H_T denote a deterministic bound on its cumulative squared Hellinger error between predicted and true symbol laws, averaged each round over the action distribution, that holds with probability at least 1−δ by time T. The rule can use T, δ and the oracle’s error bound for tuning.

$$
R_T\le C_{L,\Phi}\sqrt{T(1+H_T)}\qquad\text{with probability at least }1-\delta
$$

Can a modification of Algorithm 3’s inverse-gap-weighted exploration rule allocate probability to actions with lower-dimensional optimality cells and achieve the displayed bound for every such game? R_T sums the expected loss under each round’s action distribution minus the minimum conditional mean loss at that context. The decision step uses the game tables and the current oracle prediction. Allow polynomially many exact real arithmetic operations and comparisons in the table dimensions for preprocessing and each decision, counting oracle calls separately. Distinct loss rows, the floor in the bound and the arithmetic convention are editorial choices. The constant may depend on the entire fixed game. The authors leave the allocation to degenerate actions unspecified.

## What the evidence establishes

- **Lattimore & Szepesvári · Mar 2019** · [Theorem 2 and Theorem 4 on p. 7, p. 5](<https://proceedings.mlr.press/v98/lattimore19a/lattimore19a.pdf#page=5>) — The finite adversarial classification includes degenerate games, and NeighborhoodWatch2 achieves square-root-order regret up to logarithms under local observability. The benchmark is the best fixed action.
- **Heuillet et al. · 12 Jul 2026** · [Theorem 4.2 and Remark D.3 on pp. 25–26, p. 6](<https://arxiv.org/pdf/2402.05002v3#page=6>) — RandCBPside gives square-root-order expected regret up to logarithms in easy contextual games, including degenerate actions in its analysis. It uses linear side-information regression, confidence bounds and pseudo-counts.
- **Balagopalan et al. · 14 Oct 2026** · [Corollary 2 and Algorithm 3, p. 8](<https://arxiv.org/pdf/2610.19804v1#page=8>) — SquareCB.PMSide, which allocates exploration by inverse estimated gaps, achieves the square-root contextual rate with an online feedback regression oracle under nondegeneracy and distinct loss rows.
- **Balagopalan et al. · 14 Oct 2026** · [Appendix A.2, pp. 16–17, with the optimization problem in Section 2.3 on pp. 4–5, p. 16](<https://arxiv.org/pdf/2610.19804v1#page=16>) — The authors relate the optimal theoretical horizon exponents to a per-round minimax program through the decision-estimation coefficient and KL-based analysis. The proposed efficient rule instead uses an oracle measured by squared Hellinger error.

The equivalent best fixed action problem has root-horizon guarantees for finite locally observable games. Contexts create a different comparator, and the conjecture concerns the exploration rule coupled to the feedback-regression oracle.

## Source

Kapilan Balagopalan, Hao Qin, Kwang-Sung Jun, Chicheng Zhang · [Efficient contextual partial monitoring with general function approximation](<https://arxiv.org/pdf/2610.19804v1#page=28>) · arXiv 2610.19804v1 · Appendix C.4, final paragraph, with Definition C.2 on pp. 27–28 and Section 5 on p. 10, p. 28.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-519) · [All questions](../../../README.md)
