# How hard is reaching a goal when observations track each possible state?

FRL-207 · Revision 1 · Open question · Posed 22 Apr 2026 · [FrontierRL](https://frontierrltheory.com/questions/frl-207.html)

Planning › Belief-state planning · Known POMDP · Reachability gap complexity

An action and its observation can determine the next state whenever the current state is known. How much computation does this property save when the starting state is uncertain?

## Formulation

The input tabulates the joint kernel T(o,q′ | q,a) of a finite POMDP, a target set G, and a known initial belief b. For every current state q, action a, and observation o, at most one q′ has positive joint probability. This is posterior determinism. The planner may use the full history of actions and observations. The value Val(b) is the supremum probability of ever visiting G over all such policies. The kernel entries, initial belief, threshold v in [0,1] and positive tolerance ε are rational and encoded in binary. Distinguish the two promised cases below.

$$
\operatorname{Val}(b)=\sup_\pi\Pr^\pi_b(\exists t:\,q_t\in G),\qquad \operatorname{Val}(b)\ge v+\epsilon\quad\text{or}\quad\operatorname{Val}(b)<v.
$$

What is the tight worst-case complexity of the promise decision in the length of the input? Fijalkow and coauthors ask for the complexity after giving a triply exponential time algorithm. The tolerance is part of the input.

## What the evidence establishes

- **Fijalkow et al. · 6 Nov 2026** · [Theorem 3.4, p. 14](<https://arxiv.org/pdf/2602.07473v3#page=14>) — A finite unfolding of the belief process, with reductions inside support end components, solves this gap problem in triply exponential time. Remark 3.5 gives finite-memory strategies for approximate optimality.
- **Bordais & Raskin · Jul 2026** · [Theorems 8, 10 and 20, pp. 8, 10 and 13–14, p. 10](<https://drops.dagstuhl.de/storage/00lipics/lipics-vol374-icalp2026/LIPIcs.ICALP.2026.171/LIPIcs.ICALP.2026.171.pdf#page=10>) — The reduction to models with a fixed hidden environment expands the table exponentially while retaining polynomial bit length per probability. Combining the reduction with the parameterized space bound gives EXPSPACE for the reachability gap after making the target absorbing and observable.
- **Bordais & Raskin · 11 Feb 2026** · [Corollary 12 and its proof in Appendix B.5, p. 36, p. 10](<https://arxiv.org/pdf/2602.10938v1#page=10>) — Even with two hidden environments and unary probabilities, a polynomial-time algorithm for the prior gap would give P = NP. The proof begins from universal reachability and uses repeated prior-gap queries.
- **Madani et al. · Jul 1999** · [Theorem 4.1, p. 6](<https://cdn.aaai.org/AAAI/1999/AAAI99-077.pdf#page=6>) — The strict positive-threshold comparison can be undecidable in a general POMDP with an undiscounted reachability objective.

Computing the exact comparison at zero tolerance or supplying observations of the true current state changes the problem.

## Source

Nathanaël Fijalkow, Arka Ghosh, Roman Kniazev, Guillermo A. Pérez, Pierre Vandenhove · [Approximating the Reachability Value of Posterior-Deterministic POMDPs](<https://arxiv.org/pdf/2602.07473v3#page=49>) · arXiv 2602.07473v3 · Section 7, Conclusion, p. 49.

[Original formulation · April 2026 revision, p. 35](<https://arxiv.org/pdf/2602.07473v2#page=35>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-207) · [All questions](../../../README.md)
