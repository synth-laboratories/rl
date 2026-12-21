# When is a Gaussian approximation accurate for Q-learning?

FRL-061 · Revision 1 · Open question · Posed 15 Nov 2026 · [FrontierRL](https://frontierrltheory.com/questions/frl-061.html)

Optimization › Q-learning · A single trajectory · Wasserstein distance

A learner updates one state and action at a time. After averaging its estimates, how much does the accuracy of a Gaussian approximation depend on the rarest pair?

## Formulation

Take d state-action pairs, discount γ and deterministic rewards in [0,1]. A fixed behavior policy gives a geometrically mixing trajectory with least stationary pair probability ρ. Use Liu’s Assumptions 2.1, 3.1 and 3.2. Initialize entries in [0,1/(1−γ)] and update the visited entry with step c₀(t+b)⁻³⁄⁴ as in (S.3), with constants fixed in n. Average Q₁ through Qₙ. Let Σ be the limiting covariance in Theorem 3.1 and W₁ use Euclidean distance.

$$
W_1\bigl(\sqrt n(\bar Q_n-Q^*),\mathcal N(0,\Sigma)\bigr)
$$

Find the sharp dependence on d, γ and ρ in the n⁻¹⁄⁴ rate up to logarithms. Give uniform bounds with the mixing rate, quadratic remainder, covariance conditioning, step constants and burn-in explicit. The exponent 3/4 fixes one schedule from the paper.

## What the evidence establishes

- **Liu · 15 Nov 2026** · [Theorem 3.1, p. 6](<https://arxiv.org/pdf/2611.19850v1#page=6>) — An upper bound controls the error as the sample size grows with other parameters fixed.
- **Liu · 15 Nov 2026** · [Theorem 3.2, p. 10](<https://arxiv.org/pdf/2611.19850v1#page=10>) — A two-state example with one action makes the sample exponent sharp.
- **Liu · 20 Apr 2026** · [Corollary 5, p. 4](<https://arxiv.org/pdf/2509.18964v3#page=4>) — An earlier bound makes the parameters explicit at a slower n⁻¹⁄⁶ rate with step exponent 2/3.
- **Zhang & Xie · 11 Oct 2026** · [Theorem 2(c), p. 10](<https://arxiv.org/pdf/2609.09480v2#page=10>) — A general Wasserstein bound for Markovian stochastic approximation also fixes dimension and problem parameters.

The rarest pair has mass at most 1/d. A matching lower bound must respect that restriction and the same quantitative assumptions.

## Source

Xingtu Liu · [Sharp Gaussian Approximation for Q-Learning](<https://arxiv.org/pdf/2611.19850v1#page=14>) · arXiv 2611.19850v1 · Section 5, first direction, p. 14.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-061) · [All questions](../../../README.md)
