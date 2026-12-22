# Does the finite-horizon Gittins rule attain the exact logarithmic regret?

FRL-335 · Revision 1 · Open question · Posed 18 Nov 2015 · [FrontierRL](https://frontierrltheory.com/questions/frl-335.html)

Exploration › Stochastic bandits · Gaussian rewards · Asymptotic regret coefficient

The finite-horizon Gittins index uses the value of learning from each arm to decide which one to play. Its regret grows logarithmically for Gaussian rewards. Can it attain the optimal leading coefficient?

## Formulation

Consider d independent arms, with d fixed and at least two. Each pull of arm i gives a fresh independent Gaussian reward with fixed unknown real mean μ_i and unit variance. The learner starts with arbitrary fixed independent Gaussian priors on the means, all of positive finite variance, and knows the horizon n. For posterior mean m, variance v and remaining horizon h, define γ(m,v,h) as the supremum of E[Zτ]/E[τ] over stopping times 1≤τ≤h adapted to hypothetical observations Y_j, where Z follows N(m,v) and the Y_j given Z are iid N(Z,1). In round t choose an arm maximizing its current γ(m,v,n−t+1), breaking ties by the smallest label. Let Δ_i=max_j μ_j−μ_i and R_μ(n) be the expected sum of the gaps incurred by these choices.

$$
\lim_{n\to\infty}\frac{R_\mu(n)}{\log n}=\sum_{i:\Delta_i>0}\frac{2}{\Delta_i}
$$

Does this equality hold for every fixed vector of real means and fixed set of proper independent Gaussian priors specified above? Expectation is frequentist and conditional on the actual means. Each horizon n defines a possibly different policy. Smallest-label tie breaking is an editorial convention. The coefficient on the right is the usual sharp information-theoretic benchmark for unit-variance Gaussian bandits.

## What the evidence establishes

- **Lattimore · Jun 2016** · [Theorem 12 and equation (19), p. 11](<https://proceedings.mlr.press/v49/lattimore16.pdf#page=11>) — For this exact policy and arbitrary nondegenerate Gaussian priors, the asymptotic regret divided by log n is bounded above by a universal constant times the sum of inverse nonzero gaps.
- **Garivier et al. · 13 Oct 2018** · [Theorem 1, using the information inequality on PDF page 6, p. 9](<https://arxiv.org/pdf/1602.07182v3#page=9>) — The general change-of-measure lower bound gives the sharp logarithmic coefficient for uniformly efficient policies. The divergence between two unit-variance Gaussians is half the squared mean difference.
- **Kaufmann · 6 Nov 2017** · [Theorem 8, with the exact-index question in Section 4.2 on PDF page 13, p. 11](<https://arxiv.org/pdf/1601.01190v3#page=11>) — Two tractable index policies with exploration rates motivated by approximate Gittins indices attain the sharp asymptotic constant in exponential-family models. Section 4.2 identifies the corresponding exact Gittins claim as unresolved.

The question concerns the exact undiscounted finite-horizon index strategy with proper priors and frequentist regret.

## Source

Tor Lattimore · [Regret Analysis of the Finite-Horizon Gittins Index Strategy for Multi-Armed Bandits](<https://proceedings.mlr.press/v49/lattimore16.pdf#page=12>) · COLT 2016 · Section 4, Discussion, Asymptotic optimality, p. 12.

[Original formulation · November 2015 preprint, p. 11](<https://arxiv.org/pdf/1511.06014v1#page=11>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-335) · [All questions](../../../README.md)
