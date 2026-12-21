# How many noisy payoffs reveal which actions an equilibrium uses?

FRL-071 · Revision 1 · Open question · Posed Jun 2025 · [FrontierRL](https://frontierrltheory.com/questions/frl-071.html)

Learning theory › Matrix game identification · Adaptive noisy payoff queries · Support recovery samples

A mixed equilibrium can use only a few of the available moves. How many noisy payoff queries reveal exactly which moves it uses?

## Formulation

An unknown n-by-m zero-sum payoff matrix M has a unique equilibrium (x*, y*) with row and column supports I* and J* of the same size k≥2. The row player maximizes and the column player minimizes. An entry query returns a fresh independent sample with mean M(i,j) and centered 1-subgaussian noise. A learner knows the dimensions and confidence level δ. It chooses entries adaptively and reports two sets at a stopping time τ. Write v=(x*)ᵀ M y*. Outside the supports the margins v−(My*)ᵢ and ((x*)ᵀM)ⱼ−v are strictly positive. The learner observes no support, margin or value parameters.

$$
\Pr_M\bigl((\widehat I,\widehat J)=(I^*,J^*),\ \tau\le N(M,\delta)\bigr)\ge1-\delta
$$

What instance-dependent sample bound N(M,δ) can a single procedure guarantee across this model? Seek matching upper and lower bounds in terms of the support size, margins and any other relevant matrix quantities. The jointly high-probability sample budget and restriction to mixed equilibria specify a finite-confidence version.

## What the evidence establishes

- **Maiti et al. · 4 Sept 2024** · [Theorem 1, p. 3](<https://arxiv.org/pdf/2310.16236v3#page=3>) — For a square matrix and exact entry queries, the support size controls how many entries suffice to recover all equilibria. The upper bound scales as nk⁵ up to logarithms when the equilibrium is unique.
- **Jiang & Zhang · 13 Feb 2026** · [Theorem 2, with Theorem 1 on p. 8, p. 11](<https://arxiv.org/pdf/2602.12513v1#page=11>) — Uniform noisy sampling identifies a valid optimal linear-program basis given enough queries. The bound depends on the full matrix size, LP value gaps and conditioning of candidate bases.
- **Poiani et al. · 10 Mar 2026** · [Appendix A.4, p. 15](<https://arxiv.org/pdf/2505.22473v2#page=15>) — An asymptotic allocation theory treats Gaussian queries for finding a pair of approximately optimal mixed strategies, with correctness measured by their combined deviation gains.
- **Maiti et al. · Apr 2023** · [Theorems 7–8 and Algorithm 3, pp. 8–9, p. 8](<https://proceedings.mlr.press/v206/maiti23a/maiti23a.pdf#page=8>) — For two-column games, a gap-dependent bound permits exact support recovery in a large-gap regime. The approximate-solution lower bound is driven by support identification in a three-row family.

The target is both sets of used actions. A small duality gap for estimated strategies can permit additional actions with small weights.

## Source

Arnab Maiti · [Open Problem: Optimal Instance-Dependent Sample Complexity for finding Nash Equilibrium in Two Player Zero-Sum Matrix games](<https://raw.githubusercontent.com/mlresearch/v291/main/assets/maiti25b/maiti25b.pdf#page=3>) · COLT 2025 · PMLR 291 · Section 3, after the support-margin inequalities, p. 3.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-071) · [All questions](../../../README.md)
