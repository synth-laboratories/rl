# What is the exact worst-case revenue approximation constant of selling separately or grand bundling for an independent additive buyer?

FRL-667 · Revision 1 · Open question · Adapted from the formulation of 23 May 2014 · [FrontierRL](https://frontierrltheory.com/questions/frl-667.html)

Optimization › Mechanism design · Independent additive buyer · Simple-mechanism approximation constant

For a single additive buyer with independent item values, optimal truthful auctions may require randomized infinite menus, yet the better of selling separately and grand bundling achieves a constant fraction of optimal revenue. Sharp 2026 breakthroughs narrowed the worst-case constant inside [2.11, 2.645]. What is its exact value?

## Formulation

A monopolist sells m heterogeneous indivisible items to a single risk-neutral additive buyer whose valuation vector v = (v_1, …, v_m) in R_(≥0)^m is drawn from a product distribution D = D_1 × … × D_m. Let REV(D) denote the maximum expected revenue over all dominant-strategy incentive-compatible, individually rational (possibly randomized) mechanisms, let SREV(D) denote the optimal revenue from selling each item separately at posted prices, and let BREV(D) denote the optimal revenue from posting a single grand-bundle price.

$$
\alpha^* := \sup_{m\ge 1}\sup_{D = D_1\times\cdots\times D_m}\frac{\mathrm{REV}(D)}{\max\{\mathrm{SREV}(D),\,\mathrm{BREV}(D)\}} \in \Bigl[2.11,\; 1 + \frac{\pi^2}{6}\Bigr].
$$

Determine the exact worst-case approximation constant α^* over all finite item counts m and arbitrary independent nonnegative product distributions D, closing the remaining gap between the lower bound 2.11 and the upper bound 1 + π²/6 ≈ 2.645 (and determining whether optimal deterministic mechanisms achieve a strictly smaller worst-case ratio against REV).

## What the evidence establishes

- **Babaioff et al. · 23 May 2014** · [Abstract, p. 1, and Section 1, p. 4, p. 4](<https://arxiv.org/pdf/1405.6146v1#page=4>) — Proves the first constant-factor guarantee REV ≤ 6 max{SREV, BREV} for an independent additive buyer via core-tail decomposition.
- **Cai et al. · 24 Sept 2026** · [Abstract and Theorem 1, p. 1, p. 1](<https://arxiv.org/pdf/2609.28873v1#page=1>) — Tightens the worst-case upper bound for arbitrary independent additive items from 5.2 down to REV ≤ 3.52 max{SREV, BREV}.
- **Giannakopoulos & Hahn · 28 Sept 2026** · [Section 1, Proposition 4.10, p. 5, p. 5](<https://arxiv.org/pdf/2609.35711v1#page=5>) — Develops nonlinear mathematical programming duality to prove REV ≤ 3.5 max{SREV, BREV} for general independent items and resolves the exact two-item i.i.d. separate-selling constant.
- **Huang · 18 Oct 2026** · [Theorems 1.2–1.3, p. 3, and Section 6, p. 21, p. 3](<https://arxiv.org/pdf/2610.24973v1#page=3>) — Proves REV ≤ SREV + (π²/6) BREV ≤ 2.645 max{SREV, BREV} and raises the lower bound beyond 2 to above 2.11, leaving closing [2.11, 2.645] as an immediate open problem.

Distributions restricted to regular marginals (where REV(D) ≤ 2 BREV(D) is already tight) or identically distributed items do not resolve the general heterogeneous independent-item constant α^*.

## Source

Moshe Babaioff, Nicole Immorlica, Brendan Lucier, S. Matthew Weinberg · [A Simple and Approximately Optimal Mechanism for an Additive Buyer](<https://arxiv.org/pdf/1405.6146v1#page=4>) · arXiv 1405.6146v1 · Abstract, p. 1, and Section 1, Theorem 1, p. 4.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-667) · [All questions](../../../README.md)
