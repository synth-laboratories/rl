# Prior work · FRL-026 v1

**Priority remains unestablished.** The spherical exponential family, its uniform marginals in the standard construction, the use of independent anchor vectors and several versions of orthogonal identifiability have precedents. The question here starts with the law of the original observations. It asks for necessary and sufficient conditions for two measurable encoders to realize the exact score and the specified future marginal together.

## Source and use in planning

[Myers, Eqs. 9.13–9.15 and Theorem 9.2](https://www2.eecs.berkeley.edu/Pubs/TechRpts/2025/Archive/EECS-2025-2.pdf#page=183) gives a divergence calculation assuming the required compatibility. The [limitations section](https://www2.eecs.berkeley.edu/Pubs/TechRpts/2025/Archive/EECS-2025-2.pdf#page=191) asks for conditions guaranteeing compatibility and also discusses the Gaussian setting. [Park et al., Assumptions 1 and 2](https://arxiv.org/pdf/2610.20409v1#page=5) use optimal scoring and uniformity together for planning.

## Spherical probability

- [Jupp, Proposition 5 and the example on pp. 10–11](https://research-repository.st-andrews.ac.uk/bitstream/handle/10023/8672/Jupp_2015_JMA_Copulae_AM.pdf#page=10) describes spherical copulas including an exponential model with von Mises–Fisher conditional laws. [Lu et al., Assumption 3 and Eqs. 6–8](https://cs.uwaterloo.ca/~y328yu/publication/lu-zsgy-23/lu-zsgy-23.pdf#page=5) study the exponential dot-product family on two spheres. These constructions start with feature laws.
- On unit vectors the kernel in Section 4 of the [manuscript](../manuscript.md) is a constant multiple of a Gaussian distance kernel. [Wang and Isola, Proposition 1](https://proceedings.mlr.press/v119/wang20k/wang20k.pdf#page=5) identify uniform measure as its unique energy minimizer on the sphere. [Steinwart and Ziegel, Theorems 4.6 and 4.11](https://arxiv.org/pdf/1712.05279#page=17) study characteristic and universal kernels on spheres. Our written argument that the present marginal is forced to be uniform uses established kernel ideas.

## Identifying two representations

- [Zimmermann et al., Theorem 2](https://proceedings.mlr.press/v139/zimmermann21a/zimmermann21a.pdf#page=4) recover spherical latent structure up to an orthogonal transformation under a specified generative model. [Zaliaduonis et al., Theorem 4.4](https://arxiv.org/pdf/2606.04280#page=5) analyze almost-everywhere recovery under full diversity with a uniform latent marginal and von Mises–Fisher conditionals.
- [Roeder, Metz and Kingma, Theorem 1](https://proceedings.mlr.press/v139/roeder21a/roeder21a.pdf#page=4) derive linear identifiability from diversity. [Gupta et al., Assumption 5.2 and Theorems 5.3 and 5.5](https://arxiv.org/pdf/2602.17584#page=7) use agreement on anchor sections, invertibility and a spanning condition on outer products to establish linear and orthogonal alignment. This is particularly close to the rigidity argument. Here the second marginal equation supplies spanning, and we use just present-side reference observations and their row correlations to construct both maps from the density.

## Expressivity and search limits

[Li et al., Lemma 4.1](https://arxiv.org/pdf/2610.15388v1#page=5) give a spectral decomposition of the log ratio. [Appendix I.1](https://arxiv.org/pdf/2610.15388v1#page=45) illustrates infinite rank. Finite rank alone would allow other vector norms or a different future law. [Stuart and Wolf, Theorem 4.2 and Proposition 4.3](https://arxiv.org/pdf/2608.17203#page=11) give an approximation result for normalized encoders and a dimensional obstruction. Their [dimension versus accuracy question](https://arxiv.org/pdf/2608.17203#page=15) is separate from exact compatibility.

The search covered papers and preprints on spherical contrastive learning, kernel identifiability, multimodal alignment, spherical copulas and finite-rank factorization. It also covered public metadata and indexed AI proof archives, including Hexagon, We-Solve and MathAudit. We found no matching complete test in the material reviewed. Coverage is incomplete. An expert comparison should focus on the reduction to the law of the observations, its normalization requirements and almost-everywhere scope.
