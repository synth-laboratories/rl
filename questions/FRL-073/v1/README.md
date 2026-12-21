# Does Thompson sampling stay fast when a game has several equilibria?

FRL-073 · Revision 1 · Open question · Posed 11 Oct 2026 · [FrontierRL](https://frontierrltheory.com/questions/frl-073.html)

Learning theory › Thompson sampling · Centralized matrix-game play · Cumulative duality gap

A learner samples a possible payoff table and plays an equilibrium of that table. Can it learn just as quickly when the real game has several equilibria?

## Formulation

Use Abe, Ariu and Wang’s Nash-TS rule in Algorithm 1 on p. 4 for a fixed unknown two-player zero-sum matrix A of size m by n, with m,n≥2 and multiple Nash equilibria. A chosen entry yields its value plus independent centered Gaussian noise of known positive variance σ². Sample every entry once. On each later round independently sample each entry from a Gaussian with its empirical mean and variance σ² divided by its observation count. Select a Nash equilibrium of the sampled matrix using a fixed rule. Draw the two actions independently from the chosen strategies xₜ,yₜ and update only the observed entry. Evaluate the chosen strategies in the true matrix, including the initial rounds.

$$
\mathbb E\sum_{t=1}^T\left[\max_i(Ay_t)_i-\min_j(x_t^\top A)_j\right]=O(\sqrt T)
$$

Does the displayed bound hold for every fixed matrix with multiple equilibria, with a constant allowed to depend on the instance and noise level? The authors ask for an extension of the Nash-TS analysis. This version tests whether the square-root rate itself survives under the same sampling rule.

## What the evidence establishes

- **Abe et al. · 11 Oct 2026** · [Theorem 5.1, p. 4](<https://arxiv.org/pdf/2610.18899v1#page=4>) — With a unique true equilibrium, Nash-TS has square-root expected cumulative gap. The bound improves to logarithmic growth when the equilibrium is pure.
- **Xiang et al. · 17 Aug 2026** · [Theorem 8 and Algorithm 1 on p. 11, p. 16](<https://arxiv.org/pdf/2608.17173v1#page=16>) — OnGameLearn includes a version with posterior samples, explicit exploration and regularized play. It bounds cumulative Nash gap in probability at order T to the power 3/4 up to logarithms at fixed dimensions.
- **Hait et al. · 10 May 2026** · [Theorem 4.1, p. 7](<https://arxiv.org/pdf/2605.09363v1#page=7>) — A log-barrier algorithm obtains a high-probability last-iterate duality-gap guarantee in general games with observed action pairs. It uses a different update from Nash-TS.

Changing the posterior-sampling rule or imposing continuing exploration changes the algorithm being tested.

## Source

Kenshi Abe, Kaito Ariu, Po-An Wang · [Thompson Sampling for Learning in Zero-Sum Games](<https://arxiv.org/pdf/2610.18899v1#page=8>) · arXiv 2610.18899v1 · Section 8, last sentence, p. 8.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-073) · [All questions](../../../README.md)
