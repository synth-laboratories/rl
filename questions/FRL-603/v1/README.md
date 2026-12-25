# Can optimal memoryless stochastic policies in discounted POMDPs be approximated to a constant factor in polynomial time?

FRL-603 · Revision 1 · Open question · Adapted from the formulation of 17 Aug 2016 · [FrontierRL](https://frontierrltheory.com/questions/frl-603.html)

Partial observability › Memoryless POMDPs · Known finite model · Multiplicative approximation ratio

Finding the exact optimal memoryless stochastic policy in a discounted POMDP is NP-hard, yet practical reactive policies often perform well. Does there exist a polynomial-time algorithm achieving a constant-factor approximation to the best memoryless stochastic policy?

## Formulation

Let M=(S,A,O,P,Ω,r,γ,μ₀) be a finite discounted POMDP with nonnegative rewards r(s,a) in [0,1], discount γ in (0,1), and initial state distribution μ₀. A memoryless (reactive) stochastic policy π:O→Δ(A) maps each observation directly to a distribution over actions, with expected discounted return J(π)=𝔼[∑_{t=0}^∞ γ^t r(sₜ,aₜ)]. Let J⋆_mem = sup_{π:O→Δ(A)} J(π).

$$
\exists c\in(0,1]:\quad J(\widehat{\pi})\ge c\, J^\star_{\mathrm{mem}}\quad \text{in }\mathrm{poly}(|S|,|A|,|O|,(1-\gamma)^{-1})\text{ time}.
$$

Does there exist a universal constant c in (0,1] and a polynomial-time planning algorithm that, given any known finite discounted POMDP M with nonnegative rewards, outputs a memoryless stochastic policy π̂ attaining J(π̂) ≥ c J⋆_mem (or is constant-factor approximation NP-hard)?

## What the evidence establishes

- **Azizzadenesheli et al. · 17 Aug 2016** · [Sections 1–3, pp. 1–4, p. 3](<https://arxiv.org/pdf/1608.04996v1#page=3>) — Formulates polynomial-time constant-factor approximation of the best memoryless stochastic policy in finite discounted POMDPs as a COLT open problem, noting NP-hardness of exact optimization and non-convexity of the polynomial return objective.

The comparator J⋆_mem is restricted to memoryless stochastic policies π:O→Δ(A), not full history-dependent policies. Additive-error schemes or algorithms exponential in |O| or 1/(1−γ) do not resolve multiplicative constant-factor approximability.

## Source

Kamyar Azizzadenesheli, Alessandro Lazaric, Animashree Anandkumar · [Open Problem: Approximate Planning of POMDPs in the class of Memoryless Policies](<https://arxiv.org/pdf/1608.04996v1#page=1>) · arXiv 1608.04996v1 · Section 1, p. 1, and Section 3, Open Problem, p. 3.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-603) · [All questions](../../../README.md)
