# Can a learner find a best arm without losing a logarithm?

FRL-050 · Revision 1 · Open question · Posed 5 Nov 2021 · [FrontierRL](https://frontierrltheory.com/questions/frl-050.html)

Exploration › Best-arm identification · A reservoir of arms · Error at a fixed budget

Imagine a pool of machines. Several pay the highest average reward. A learner can try a fresh machine or play a familiar one. How quickly can it drive down the chance of recommending an inferior machine?

## Formulation

Each of T pulls either samples a fresh arm independently from a reservoir or reuses an earlier arm. Each arm gives independent rewards in [0,1] from its own fixed law. A fresh arm has the highest mean with probability p strictly between zero and one. The gap Δ from this mean to the supremum of all smaller means is positive. Only T is given. Let e(T) be the probability that the final recommendation is suboptimal.

$$
e(T)\le C\log(eT)\exp\!\left(-c\,T p\Delta^2\right)
$$

Can one algorithm achieve this bound for all reservoirs and budgets with universal positive constants c and C? The question concerns removing the factor log T from the denominator inside the exponential. The displayed bound allows a logarithmic prefactor.

## What the evidence establishes

- **de Heide et al. · 23 Mar 2021** · [Version 1, Algorithm 2 and Theorem 5, p. 9](<https://arxiv.org/pdf/2103.12452v1#page=9>) — The first draft put a function of the gap in the exponent instead. The revision changed the allocation rule and replaced this guarantee.
- **de Heide et al. · 5 Nov 2021** · [Version 2, Theorem 4, p. 8](<https://arxiv.org/pdf/2103.12452v2#page=8>) — Elimination repeatedly drops weak arms and draws fresh ones. It gives an error bound with T divided by log T in the exponent, without knowing either the gap or the fraction of best arms.
- **de Heide et al. · 5 Nov 2021** · [Version 2, Theorem 5, p. 9](<https://arxiv.org/pdf/2103.12452v2#page=9>) — For small p and Δ the lower bound has exponent of order T p Δ². It leaves open whether the logarithmic loss is necessary.
- **Gong & Sellke · 3 Jun 2023** · [Section 1.3 and Theorem 1.4 on p. 8, p. 5](<https://arxiv.org/pdf/2306.01995v1#page=5>) — A lower bound for finding an arm above a threshold allows reservoirs without an isolated top mean. Its hard instance does not satisfy the gap condition here.
- **Zhao et al. · Jul 2023** · [Theorem 14, p. 43](<https://proceedings.mlr.press/v202/zhao23g/zhao23g.pdf#page=43>) — The guarantee for returning a good arm by successive halving uses an effective sample count of t divided by 4 log t.
- **Pilliat · 17 Jun 2026** · [Section 4.2 and discussion of Theorem 2.1 on p. 5, p. 9](<https://arxiv.org/pdf/2510.27319v3#page=9>) — The two-mean example recovers the budget dependence up to logarithmic factors. Those factors matter here.

The recommendation must be truly optimal. An expected stopping time at a prescribed confidence level gives a different guarantee from a fixed cap on every run. A bound that assumes a known gap or fraction of best arms also changes the question.

## Source

Rianne de Heide, James Cheshire, Pierre Ménard, Alexandra Carpentier · [Bandits with many optimal arms](<https://arxiv.org/pdf/2103.12452v2#page=3>) · arXiv 2103.12452v2 · Section 1.2, best-arm identification, p. 3.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-050) · [All questions](../../../README.md)
