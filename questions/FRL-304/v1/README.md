# What is the sharp error in estimating weak hidden temporal dependence?

FRL-304 · Revision 1 · Open question · Posed 24 Jun 2021 · [FrontierRL](https://frontierrltheory.com/questions/frl-304.html)

Partial observability › Hidden model learning · Two-state hidden Markov model · Minimax eigenvalue error

A hidden state can change almost independently from one observation to the next. With weakly informative emissions, it is difficult to tell how much temporal dependence the hidden process retains.

## Formulation

Observe n successive symbols from a stationary two-state hidden Markov model. The transition probabilities are p from 0 to 1 and q from 1 to 0, with p,q∈[δ,1]. Conditional on the hidden chain, the symbols are independent and have unknown emission probability vectors f₀,f₁ on an alphabet of size K≥2. The parameter class Θ consists of models with |λ|≥ε, 1−|λ|≥L and ||f₀−f₁||₂≥ζ, where λ=1−p−q. Fix L in (0,1/3], let δ lie in (0,1/6], and take ε in (0,ε₀] and ζ in (0,ζ₀] for sufficiently small fixed bounds. Let Rₙ be the infimum over measurable observation-only estimators and radii r≥0 such that sup_{Θ} Pr(|λ̂−λ| exceeds r)≤1/10. Consider 3≤nδ²ε²ζ⁴ and nδ²ε⁴ζ⁴ below one.

$$
R_n=\Theta_{K,L}\left(\frac{1}{\sqrt n\,\delta\varepsilon\zeta^2}\right)
$$

Does the existing upper error bound remain sharp throughout this intermediate sample-size regime, or can the signed second eigenvalue λ of the hidden transition matrix be estimated at a better rate there? Constants are uniform in n, δ, ε and ζ. The fixed 90% confidence and lower threshold 3 specify an editorial slice of the gap identified by the authors.

## What the evidence establishes

- **Abraham et al. · 24 Oct 2022** · [Theorem 2, item 2, p. 5](<https://arxiv.org/pdf/2106.12936v3#page=5>) — A minimum-distance estimator achieves the displayed absolute error scale whenever nδ²ε²ζ⁴≥log(10), for the fixed confidence used here.
- **Abraham et al. · 24 Oct 2022** · [Theorem 3, item 2, p. 6](<https://arxiv.org/pdf/2106.12936v3#page=6>) — A matching absolute-error lower bound with failure probability at least 1/4 holds when nδ²ε⁴ζ⁴≥1. This requires a larger sample for small ε.
- **Abraham et al. · Jul 2025** · [Theorem 5, after Theorem 2 on PDF page 6, p. 11](<https://jmlr.org/papers/volume26/24-2230/24-2230.pdf#page=11>) — The authors obtain matched asymptotic rates for estimating the entire hidden transition matrix with continuous, smooth emission densities. Their lower-bound regime is nδ²ε⁴ζ⁶≥1, outside the gap here for small ζ.
- **Pham et al. · 31 Oct 2026** · [Proposition 3.2, Theorem 3.1 on page 14 and Section 2.1 on page 7, p. 15](<https://arxiv.org/pdf/2611.00680v1#page=15>) — A Gaussian-emission HMM analysis controls latent recovery by emission separation. It assumes known common covariance and independent trajectories of fixed length, with a different target and sampling regime.

Estimating the hidden eigenvalue from observed hidden states, or estimating the prediction law rather than the hidden parameter, changes the task.

## Source

Kweku Abraham, Elisabeth Gassiat, Zacharie Naulet · [Fundamental limits for learning hidden Markov model parameters](<https://arxiv.org/pdf/2106.12936v3#page=6>) · arXiv:2106.12936v3 · Section VII, first parameter-gap discussion, Theorem 2 item 2 on p. 5 and Theorem 3 item 2 on p. 6, p. 6.

[Original formulation · June 2021 preprint, PDF page 9](<https://arxiv.org/pdf/2106.12936v1#page=9>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-304) · [All questions](../../../README.md)
