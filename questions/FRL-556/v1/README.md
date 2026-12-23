# Can a dueling bandit adapt to an unknown zooming dimension?

FRL-556 · Revision 1 · Open question · Adapted from the formulation of 11 Aug 2026 · [FrontierRL](https://frontierrltheory.com/questions/frl-556.html)

Learning theory › Dueling bandits · Stochastic continuous-action comparisons · Regret of both arms

Good actions can occupy a much simpler region than the full action space. Can a learner discover the size of that region from noisy comparisons and adapt its search accordingly?

## Formulation

The action space is the d-dimensional unit cube with the maximum norm. An unknown real utility f is 1-Lipschitz. In round t the learner chooses xₜ and yₜ from past observations and sees only a Bernoulli comparison with conditional mean ρ(f(xₜ)−f(yₜ)). The unknown link ρ maps [−1,1] to [0,1], satisfies ρ(−z)=1−ρ(z), and for z₁ strictly larger than z₂ its secant slope lies between positive constants λ and Γ. For a maximizer x⋆ put Δ(x)=ρ(f(x⋆)−f(x))−1/2. Suppose there are finite constants C≥1 and D≥0 such that for each ε in (0,1] the set of points with Δ(x)≤ε can be covered by at most Cε⁻ᴰ balls of radius ε. The learner receives the horizon T, confidence parameter δ and upper slope bound Γ. It is given none of λ, D or C.

$$
R(T)=\sum_{t=1}^{T}\bigl(\Delta(x_t)+\Delta(y_t)\bigr)\ \le\ \widetilde O\!\left(T^{(D+1)/(D+2)}\right)
$$

Can a single algorithm guarantee this bound with probability at least 1−2δ for every T≥2 and δ in (0,1/2) for every such covering exponent D? Allow logarithms in T and 1/δ and constants depending on d, C and the slope bounds. Both chosen actions count toward regret.

## What the evidence establishes

- **Sharma et al. · 11 Aug 2026** · [Theorem 5.4 and Lemma 5.1 (p. 6), p. 7](<https://arxiv.org/pdf/2604.00523v2#page=7>) — The authors report the target bound on an event of probability at least 1−2δ. Their algorithm ARC-DUELLI uses D to set the recursion depth.
- **Sharma et al. · 11 Aug 2026** · [Theorem 6.1 and Corollary 6.2, p. 8](<https://arxiv.org/pdf/2604.00523v2#page=8>) — For the linear link a reduction from scalar-feedback bandits transfers the lower-bound exponent. This comparison leaves adaptation to the unknown dimension under the full link class unresolved.
- **Feng · 4 Sept 2026** · [Theorem 1 and §1 (p. 1), p. 2](<https://arxiv.org/pdf/2609.05214v1#page=2>) — Count-Adaptive BLiN adapts to the covering exponent and constant from observations of scalar rewards. Its feedback reveals information about an individual arm’s mean.
- **Ailon et al. · Jun 2014** · [Theorem 3.1 and Corollary 3.2 (p. 5), p. 4](<https://proceedings.mlr.press/v32/ailon14.pdf#page=4>) — Doubler transfers expected cardinal regret to duels for the linear link. Its analysis does not give the stated high-probability bound for the full bi-Lipschitz link class.
- **Bubeck et al. · May 2011** · [Theorem 6 (printed p. 1670), p. 16](<https://www.jmlr.org/papers/volume12/bubeck11a/bubeck11a.pdf#page=16>) — HOO adapts in expectation to near-optimality geometry without a dimension input under its scalar-payoff and covering assumptions.

This version asks for the high-probability regret guarantee of Theorem 5.4 with a known horizon and no memory constraint. It restricts the covering condition to radii at most the diameter of the cube. The literal all-positive-radii condition on p. 4 would require fewer than one ball at large radii whenever D is positive.

## Source

Mudit Sharma, Shweta Jain, Vaneet Aggarwal, Ganesh Ghalme · [Lipschitz Dueling Bandits over Continuous Action Spaces](<https://arxiv.org/pdf/2604.00523v2#page=10>) · arXiv 2604.00523v2 · Section 8, first future direction, p. 10.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-556) · [All questions](../../../README.md)
