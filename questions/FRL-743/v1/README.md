# What is the sharp worst-case distortion exponent for embedding general n-state directed MDP value quasimetrics into convex combinations of quasipartitions and Poisson Quasimetric Embeddings?

FRL-743 · Revision 1 · Open question · Adapted from the formulation of 30 Jun 2022 · [FrontierRL](https://frontierrltheory.com/questions/frl-743.html)

Representation learning › Quasimetric value embedding distortion · General n-state directed MDP value quasimetrics under PQE and IQE · Worst-case distortion exponent and minimal latent dimension

While Bourgain's theorem pins universal symmetric metric distortion at Θ(log n), embedding arbitrary n-point directed MDP value quasimetrics into convex combinations of 0-1 quasipartitions (Poisson Quasimetric Embeddings) still exhibits a wide polynomial gap between Ω(n^(1/7) / log^(4/7) n) and O(n)—and universal architectures like IQE-maxmean lack tight latent-dimension-versus-distortion bounds.

## Formulation

In deterministic goal-conditioned MDPs with non-positive step rewards, negated optimal values d(s, g) = −V*(s; g) range over all finite quasimetrics on the n-state space S (satisfying d(x, x) = 0, d(x, y) ≥ 0, and triangle inequality without symmetry). Poisson Quasimetric Embeddings (PQEs) parameterize differentiable quasimetrics as convex combinations of 0-1 quasipartitions. Let dist_PQE(n) be the worst-case multiplicative distortion (with violation 1) over all n-point quasimetrics, and for universal architectures such as IQE-maxmean let m(n, κ) denote the minimal latent dimension achieving distortion at most κ.

$$
\Omega\!\left(\frac{n^{1/7}}{\log^{4/7}n}\right)\le \mathrm{dist}_{\mathrm{PQE}}(n)\le O(n),\qquad \mathrm{dist}_{\mathrm{PQE}}(n,t)\le O(t\log^2 n).
$$

First, what is the exact worst-case distortion exponent θ* = lim_{n→∞} log dist_PQE(n) / log n in [1/7, 1]—and the tight dependence on quasimetric treewidth t—for embedding general n-point quasimetrics into convex combinations of 0-1 quasipartitions / PQEs? Second, for universal quasimetric architectures (IQE-maxmean, DeepNorm, WideNorm), what is the sharp minimal latent dimension m(n, κ) needed for worst-case distortion at most κ?

## What the evidence establishes

- **Mémoli et al. · 3 Aug 2016** · [Section 4.1, Corollary 19, p. 11, and Section 4.2, Theorems 21–22, pp. 12–13, p. 12](<https://arxiv.org/pdf/1608.01396v1#page=12>) — Proves O(t log^2 n) distortion into convex combinations of 0-1 quasimetrics at treewidth t and establishes the Ω(n^(1/7) / log^(4/7) n) general worst-case lower bound.
- **Wang & Isola · 4 Oct 2022** · [Section 5.4, Theorem 5.2, p. 7, Appendix B, p. 20, and Appendix C.3.2, Theorem C.4, p. 37, p. 7](<https://arxiv.org/pdf/2206.15478v4#page=7>) — Proves O(t log^2 n) distortion with violation 1 for PQE-LH and PQE-GG and calls for sharper complexity bounds connecting quasimetric learnability to quasimetric treewidth.
- **Wang & Isola · 5 Jan 2024** · [Section 4, Theorems 2–4, p. 6, p. 6](<https://arxiv.org/pdf/2211.15120v2#page=6>) — Proves universal representation of finite quasimetrics by IQE-maxmean, DeepNorm, and WideNorm at sufficiently large latent dimension, without pinning down tight m(n, κ) scaling.

Symmetric metric embedding theorems (such as Bourgain's O(log n) bound), sparse-training-set violation lower bounds for unconstrained MLPs, or unbounded-dimension universality proofs without quantitative dimension–distortion laws do not resolve these questions.

## Source

Tongzhou Wang, Phillip Isola · [On the Learning and Learnability of Quasimetrics](<https://arxiv.org/pdf/2206.15478v4#page=7>) · ICLR 2022 · arXiv 2206.15478v4 · Section 5.4, Theorem 5.2, p. 7, Appendix B, p. 20, and Appendix C.3.2, Theorem C.4, p. 37.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-743) · [All questions](../../../README.md)
