# Can we compute the query growth rate of a recursive decision tree?

FRL-183 · Revision 1 · Open question · Posed 12 Jan 2026 · [FrontierRL](https://frontierrltheory.com/questions/frl-183.html)

Planning › Game tree evaluation · Recursive Boolean rules · Leaf query growth

A Boolean rule repeated across a tree can sometimes be evaluated by reading far fewer leaves than the tree contains. Can an algorithm compute the growth rate of the optimal randomized query budget from the rule alone?

## Formulation

The input is the complete table of a possibly partial Boolean rule f on n bits, with undefined entries marked. In the depth-k repetition, each internal node applies f to the outputs of n children on disjoint leaf blocks. An assignment of leaf bits is valid when every required application of f is defined. At unit cost a randomized decision tree can read any chosen leaf bit. For each valid assignment it must return the correct root bit with probability at least 2/3. The cost R is the smallest worst-case query budget over such algorithms, counting the deepest deterministic tree in the randomized algorithm's support. The computation of the limiting rate also receives a positive precision integer m.

$$
\left|\mathcal A(f,m)-\lim_{k\to\infty}R(f^{\circ k})^{1/k}\right|\le 2^{-m}
$$

Must a single Turing machine halt with a rational estimate satisfying the displayed bound for every f and m? The error tolerance of two to the minus m is an editorial convention. The target is the limiting exponential base across depths. The question places no bound on running time.

## What the evidence establishes

- **Al-Dhalaan & Ben-David · 12 Jan 2026** · [Sections 1.2–1.3 and Theorem 1, p. 3](<https://arxiv.org/pdf/2601.08073v1#page=3>) — For binary NAND the exact base is approximately 1.686. For recursive ternary majority the bounded-error and zero-error bases coincide, and the paper reports bounds of about 2.596 and 2.650 on their common value.
- **Ben-David et al. · 26 Aug 2022** · [Section 1.6, p. 7](<https://arxiv.org/pdf/2208.12896v1#page=7>) — Linearized query complexity and quantum query complexity each lower-bound the randomized growth rate up to constants. The authors suggested characterizing the rate by simpler quantities computable from the truth table.
- **Al-Dhalaan & Ben-David · 12 Jan 2026** · [Corollary 56, p. 18](<https://arxiv.org/pdf/2601.08073v1#page=18>) — The ordinary query complexity of the single rule times its logarithm upper-bounds the limiting rate up to a constant factor.
- **Meiburg · 22 Oct 2026** · [Theorem 10.7, p. 53](<https://arxiv.org/pdf/2610.31638v1#page=53>) — A family of total Boolean rules has a logarithmic-factor separation between the one-level query budget and the limiting rate, matching the order of the general bound.

Here the unknown input is an assignment of leaf bits and any bit is directly queryable. A search tree with sampled rewards and restricted rollout access has a different observation model.

## Source

Bandar Al-Dhalaan, Shalev Ben-David · [Monte Carlo to Las Vegas for Recursively Composed Functions](<https://arxiv.org/pdf/2601.08073v1#page=2>) · arXiv 2601.08073v1 · Section 1.2, Open Problem 1, p. 2.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-183) · [All questions](../../../README.md)
