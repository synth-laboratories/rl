# Can adaptive sampling universally beat equal allocation with three or more Bernoulli arms?

FRL-314 · Revision 1 · Open question · Posed 23 Aug 2023 · [FrontierRL](https://frontierrltheory.com/questions/frl-314.html)

Exploration › Adaptive experimental design · Bernoulli bandit · Instance-wise error exponent

With two Bernoulli actions, no adaptive experiment can asymptotically improve upon equal allocation everywhere. The analogous answer for three or more Gaussian actions is different. Can adaptive allocation deliver a universal improvement for more than two Bernoulli actions?

## Formulation

Fix an integer K of at least three and K independent Bernoulli arms with unknown means μ∈(0,1)ᴷ and a unique best arm. For each integer budget T of at least K, a learner A_T knows K and T and adaptively chooses arms for T pulls, then recommends one arm. Let p_A(T,μ) be its error probability over rewards and learner randomness. For the algorithm sequence A, write E_A(μ)=liminf as T→∞ of −log p_A(T,μ)/T, with a zero error probability having infinite exponent. Uniform allocation U pulls the arms equally up to integer rounding and recommends an empirical best arm using a fixed label rule for ties.

$$
\forall\mu\;E_A(\mu)\ge E_U(\mu),\qquad\exists\mu'\;E_A(\mu')>E_U(\mu')
$$

For every fixed K of at least three, does some algorithm sequence A whose rules are independent of the unknown μ satisfy both inequalities? The exponent uses a lower limit over budgets, equivalent to an upper limit of reciprocal error complexity for positive rates. The original two-arm impossibility leaves this question for larger K.

## What the evidence establishes

- **Wang et al. · Jul 2024** · [Theorem 2.2 and Definition 2.1, p. 3](<https://raw.githubusercontent.com/mlresearch/v235/main/assets/wang24c/wang24c.pdf#page=3>) — With exactly two Bernoulli arms, no sampling and decision algorithm is at least as good as equal allocation everywhere and better somewhere.
- **Peng & Wu · 12 Dec 2026** · [Theorem 7.3 and Section 7.5 on p. 45, p. 43](<https://raw.githubusercontent.com/zxcipo753/fixed-budget-bai-universal-prices-nef/v1.0.0/main.pdf#page=43>) — A December 2026 preprint rules out improvement over uniform allocation throughout the Bernoulli class for nonuniform fixed-weight permanent elimination schedules. It leaves unrestricted adaptive policies open.
- **Imbens et al. · 5 Jun 2025** · [Theorem 5 and Example 1, p. 8](<https://arxiv.org/pdf/2506.05329v1#page=8>) — A preprint shows strict improvement of the exponent on every unique-best Gaussian instance of common known variance for K≥3 by batched elimination.
- **Li & Wan · 1 Dec 2026** · [Theorem 6 and its discussion, p. 29](<https://arxiv.org/pdf/2611.41669v2#page=29>) — For each configuration in a common natural exponential family, including Bernoulli, equal allocation mixed with a sufficiently small tracking fraction strictly improves the rate for K≥3. The admissible tracking fraction depends on the unknown instance.

A stronger comparator can optimize its static allocation using the true means, posing a different optimality question.

## Source

Po-An Wang, Kaito Ariu, Alexandre Proutiere · [On Universally Optimal Algorithms for A/B Testing](<https://raw.githubusercontent.com/mlresearch/v235/main/assets/wang24c/wang24c.pdf#page=2>) · ICML 2024, PMLR 235 · Introduction, Open problem 1 and contribution (c), p. 2.

[Earlier explicit strict-improvement formulation · August 2023 preprint, p. 5](<https://arxiv.org/pdf/2308.12000v1#page=5>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-314) · [All questions](../../../README.md)
