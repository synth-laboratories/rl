# Can geometric limits on reward drift make a bandit learn faster?

FRL-367 · Revision 1 · Open question · Posed 22 Oct 2024 · [FrontierRL](https://frontierrltheory.com/questions/frl-367.html)

Learning theory › Structured nonstationarity · Smooth continuous bandits · Minimax dynamic regret

A changing reward landscape can be constrained by the size of its pointwise changes or by their norm in a smooth function space. Does the second type of constraint ever reduce the optimal regret exponent?

## Formulation

A learner repeatedly chooses xₜ in [0,1]ᵈ and observes fₜ(xₜ) plus independent centered Gaussian noise of fixed positive variance. Each unknown fₜ has norm at most B in the reproducing kernel Hilbert space Hₖ of a normalized Matérn kernel k of smoothness ν strictly positive and fixed positive length scale. The functions are fixed before interaction. Compare two classes with the same total variation budget Δ over successive functions, measured either by the Hilbert norm ‖·‖ₖ or by the supremum norm ‖·‖∞. In each class let ℛⱼ(T,Δ) be the minimax expected sum of maxₓ fₜ(x)−fₜ(xₜ) over T rounds. The learner may know the class, budget, horizon and kernel. Keep the function-class and noise parameters fixed.

$$
\exists d,\nu,\beta:\quad \alpha_k<\alpha_\infty,\qquad \alpha_j=\limsup_{T\to\infty}\frac{\log\mathcal R_j(T,T^\beta)}{\log T}
$$

With the common positive norm bound B, noise variance and kernel length scale fixed, does the displayed strict improvement in the time exponent hold for some integer d≥1, finite positive smoothness ν and β in [0,1)? The power-law budget and exponent comparison specify an editorial reading of the regimes in Section 4.2 and question (i).

## What the evidence establishes

- **Cai & Scarlett · May 2025** · [Theorem 2, p. 4](<https://raw.githubusercontent.com/mlresearch/v258/main/assets/cai25a/cai25a.pdf#page=4>) — For variation measured by the supremum norm, the worst-case expected regret lower bound is of order Δ raised to ν/(3ν+d) times T raised to (2ν+d)/(3ν+d).
- **Cai & Scarlett · May 2025** · [Theorem 3, p. 5](<https://raw.githubusercontent.com/mlresearch/v258/main/assets/cai25a/cai25a.pdf#page=5>) — For variation measured by the Hilbert norm, the worst-case expected regret lower bound is Δ raised to ν/(2ν+d) times T raised to (ν+d)/(2ν+d) when ν is at most d. For ν at least d the lower bound is Δ to the one-third times T to the two-thirds.
- **Iwazaki & Takeno · May 2025** · [Theorem 5 and Remark 1, p. 7](<https://raw.githubusercontent.com/mlresearch/v258/main/assets/iwazaki25a/iwazaki25a.pdf#page=7>) — For a known supremum-norm variation budget, restarting phased elimination with random query order attains the rate of the supremum-norm lower bound, up to logarithms, in high probability and expectation. The continuous-domain extension in Section 5 covers Matérn smoothness above one.

A fixed finite action set or a stochastic process prior over the reward functions gives a different bandit model.

## Source

Xu Cai, Jonathan Scarlett · [Lower Bounds for Time-Varying Kernelized Bandits](<https://raw.githubusercontent.com/mlresearch/v258/main/assets/cai25a/cai25a.pdf#page=7>) · AISTATS 2025 · Section 5, question (i), continuing on p. 9, p. 7.

[Original formulation · October 2024 preprint, Section 5, question (iii), p. 9](<https://arxiv.org/pdf/2410.16692v1#page=9>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-367) · [All questions](../../../README.md)
