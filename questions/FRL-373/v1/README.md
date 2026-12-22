# Can Thompson sampling retain its dimension dependence for nonmonotone convex ridge losses?

FRL-373 · Revision 1 · Open question · Posed 10 Sept 2026 · [FrontierRL](https://frontierrltheory.com/questions/frl-373.html)

Exploration › Bayesian ridge bandits · Hidden ridge direction · Bayesian regret

A convex loss may turn around as one moves along its unknown relevant direction. Does this increase the dimension dependence of exact posterior sampling beyond the bound known for monotone convex losses?

## Formulation

Let K be a compact convex body in ℝᵈ, d ≥ 1, containing the origin, with diameter D and nonempty interior. Draw one hidden f from an arbitrary known prior ξ on convex 1-Lipschitz f:K→[0,1] of the form f(x)=ℓ(⟨x,θ⟩), for unknown θ∈ℝᵈ and unknown convex ℓ:ℝ→ℝ. Both θ=0 and nonmonotone links are allowed. At round t, draw a fresh posterior sample fₜ and play Xₜ=χ(fₜ) for a fixed measurable minimizer selection χ. Observe Bernoulli Yₜ of mean f(Xₜ) conditional on the history, Xₜ and f. Take any σ-algebra making point evaluations and χ measurable. Bayesian regret BRegₙ is the expected sum of f(Xₜ)−minₓf(x) across n rounds.

$$
\sup_{\xi,\chi}\operatorname{BReg}_n(\mathrm{TS}_{\chi};\xi)\le\widetilde O(d^{5/2}\sqrt n)
$$

Can the monotone-link bound hold for the entire convex ridge class, for every d, K, ξ, χ and n ≥ 1, with a universal constant and at most logarithmic factors in n, d and max(1,D)? Posterior sampling and minimization may be computationally unrestricted.

## What the evidence establishes

- **Bakhtiari et al. · 2 Jul 2025** · [Theorem 6, p. 7](<https://raw.githubusercontent.com/mlresearch/v291/main/assets/bakhtiari25a/bakhtiari25a.pdf#page=7>) — Exact Thompson sampling for the monotone-link subclass attains a Bayesian regret bound of order d to the five-halves times square root of n, up to logarithms.
- **Li · 10 Sept 2026** · [Theorem 3.1, p. 4](<https://arxiv.org/pdf/2609.10981v1#page=4>) — The September 2026 preprint gives a regret bound of order d to the nine-halves times square root of n, up to logarithms, for arbitrary convex ridge links under the stated policy.
- **Li · 10 Sept 2026** · [Section 9, citing Proposition 3.5 and Proposition E.1, p. 12](<https://arxiv.org/pdf/2609.10981v1#page=12>) — The proof pays additional dimension factors for handling nonmonotone links. Some associated geometric bounds are sharp. The author leaves the sharper regret exponent open.
- **Lattimore · 6 Jun 2021** · [Theorem 2, revised preprint, p. 2](<https://arxiv.org/pdf/2106.00444v2#page=2>) — With a domain containing the unit sphere, a fixed hidden direction, changing convex links and exact loss observations, the minimax regret is at most order d times square root of n up to a logarithm. This is an existence result for policies in general.

Known links, changing minimizer tie rules and other policies give distinct questions.

## Source

Xuan Li · [Thompson Sampling for Non-Monotone Convex Ridge Bandits: Monotonicity Is Not Needed for Polynomial Regret](<https://arxiv.org/pdf/2609.10981v1#page=12>) · arXiv 2609.10981v1 · Section 9, Discussion, p. 12.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-373) · [All questions](../../../README.md)
