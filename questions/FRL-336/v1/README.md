# Can two possible reward means attain the worst Gaussian bandit risk?

FRL-336 · Revision 1 · Conjecture · Posed 13 Dec 2021 · [FrontierRL](https://frontierrltheory.com/questions/frl-336.html)

Exploration › Minimax bandits · Gaussian diffusion · Bayes risk

A learner can stop experimenting and take a known reward. Independent numerical studies suggest that a distribution over only two possible unknown reward means maximizes the minimal Bayes risk.

## Formulation

Use a Gaussian one-armed bandit with two choices over n rounds. The known arm always returns zero, and the unknown arm gives independent N(μ/√n,1) rewards conditional on a fixed local mean μ. For each compactly supported probability law m on the real line, draw μ from m at the start. A policy knows the prior m, horizon and variance, and may randomize using only past actions and observed rewards. Let V*(0;m) be the limiting minimal Bayes risk given by the viscosity solution in equation (2.8) at the initial state. Equivalently it is the limit as n grows of the infimum over policies of expected cumulative regret against the arm with the greater true mean, divided by √n. Nature ranges over all compactly supported priors as in (5.8).

$$
\sup_m V^*(0;m)= \max_{u<0<v,\,0<p<1}V^*(0;p\delta_u+(1-p)\delta_v)
$$

Do numbers u and v of opposite signs and a mixing probability p strictly between zero and one exist for which the two-point prior attains the supremum over all compactly supported priors? The target is the least-favorable prior of the local diffusion experiment.

## What the evidence establishes

- **Adusumilli · 3 May 2025** · [Section 2.2.3, equation (2.8), Theorems 1–2 on pp. 15–16, p. 10](<https://arxiv.org/pdf/2112.06363v16#page=10>) — The one-armed Gaussian Bayes optimum has a PDE characterization. Its discrete finite-horizon analogue converges to the unique viscosity solution under the stated regularity assumptions.
- **Adusumilli · 3 May 2025** · [Section 2.4, p. 14](<https://arxiv.org/pdf/2112.06363v16#page=14>) — Numerical minimax computation proposes a prior concentrated at approximately −2.5 and 1.7, with mass about 0.415 on the positive mean and normalized risk near 0.373 for unit variance.
- **Kolnogorov · Apr 2015** · [Section 4, pp. 12–13 (printed 110–111), p. 12](<https://m.mathnet.ru/php/getFT.phtml?jrnid=ppi&paperid=2173&what=fullt&option_lang=rus#page=12>) — In 2015 Kolnogorov assumed two support points, then numerically optimized their locations and mixing probability. The candidate means are approximately −2.52 and 1.65, with mass 0.38 on the positive mean. Numerical maxima of the candidate rule gave risk near 0.37.
- **Kolnogorov · 25 Jan 2019** · [Section 4, pp. 19–20, p. 19](<https://arxiv.org/pdf/1901.08845v1#page=19>) — The subsequent analysis of the Gaussian one-armed bandit also assumes two-point support and gives numerical optimization and risk curves with similar support locations and maximal risk near 0.37.

The known outside option is available at each step of an undiscounted finite-horizon experiment, with cumulative regret evaluated on the local scale. This differs from discounted infinite-horizon bandits and sequential identification with a cost of sampling.

## Source

Karun Adusumilli · [Risk and Optimal Policies in Bandit Experiments](<https://arxiv.org/pdf/2112.06363v16#page=14>) · arXiv 2112.06363v16 · Section 2.4, equations (2.9)–(2.10) and following conjecture, p. 14.

[Explicit conjecture · December 2021 preprint, p. 11](<https://arxiv.org/pdf/2112.06363v1#page=11>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-336) · [All questions](../../../README.md)
