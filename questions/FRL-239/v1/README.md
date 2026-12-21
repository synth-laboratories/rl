# Can ghost-point diffusion maps recover Dirichlet eigenfunctions at a provable rate?

FRL-239 · Revision 1 · Open question · Posed 7 Jun 2020 · [FrontierRL](https://frontierrltheory.com/questions/frl-239.html)

Representation learning › Spectral feature recovery · Deterministic state samples with boundary · Maximum eigenfunction error

Laplacian eigenfunctions can serve as basis functions for value approximation. Jiang and Harlim ask for spectral error bounds for a point-cloud method that handles a boundary by extrapolating to points outside it.

## Formulation

Take the semi-torus embedded by Equation (17) with a = 2, operator Δ in (51) and homogeneous Dirichlet conditions at both ends of the azimuthal angle. Use N samples on refining deterministic uniform grids in its two angles, counting the periodic endpoint once. The input is the embedded points, boundary labels and the first inward grid neighbor of each boundary point. Place K exterior points at successive multiples of each boundary secant step. On the augmented cloud, form the density-corrected, row-normalized Gaussian kernel P at bandwidth ε and use (P−I)/ε. Eliminate boundary and exterior values by zero boundary values and Algorithm 5.1’s linear extrapolation. For a fixed simple Dirichlet eigenvalue λ of Δ with eigenfunction u, scale the sampled u and the computed right eigenvector to unit empirical root-mean-square on the interior grid Xᵢ.

$$
|\widehat\lambda-\lambda|+\inf_{|z|=1}\|\widehat u-zu\|_{\ell^\infty(X_i)}\le r_N\to0
$$

Under what joint choice of bandwidth and ghost-point layers can Algorithm 5.1 provably return a corresponding eigenpair with the displayed error bound as the grid grows? Figure 19 motivates measuring maximum error over the sampled interior, including points next to the boundary. The simple eigenvalue, common normalization, phase alignment and full Gaussian kernel are editorial choices that specify one version of the authors’ question.

## What the evidence establishes

- **Yan et al. · 28 May 2021** · [Lemma 2.3, with Theorem 3.7 on p. 13 and Section 5 on p. 19, p. 7](<https://arxiv.org/pdf/2105.13835v1#page=7>) — The same linear-extrapolation variant has pointwise consistency on smooth inputs. The paper also gives time-stepping solution bounds and computes Dirichlet eigenpairs numerically for a one-dimensional example.
- **Peoples & Harlim · 7 May 2025** · [Theorem E.1, with Theorem 4.1 on p. 8, p. 28](<https://arxiv.org/pdf/2110.06988v4#page=28>) — An estimator based on a symmetric graph Laplacian and a discarded boundary strip gives rates for eigenvalues and for eigenvectors in empirical L² on the retained samples.
- **Bhattacharya · 12 Mar 2026** · [Theorem 1.2 and Corollary 1.3, p. 3](<https://arxiv.org/pdf/2603.12371v1#page=3>) — A truncated proximity graph with a cylindrical boundary gives two-sided comparisons to Dirichlet eigenvalues of nearby domains. These bounds concern eigenvalues and use a different boundary construction.
- **Mahadevan & Maggioni · 17 Jul 2006** · [Section 9.1, example (ii), with continuous-state basis construction on p. 17, p. 44](<https://all.cs.umass.edu/pubs/2006/mahadevan_m_TECH06-35.pdf#page=44>) — The proto-value function framework gives the Dirichlet Laplace–Beltrami Green operator as an example for constructing and extending spectral features in continuous state spaces.

The input is a spatial point cloud with explicit boundary information. Learning the operator from policy trajectories or controlling the error between sample locations requires additional assumptions.

## Source

Shixiao Willing Jiang, John Harlim · [Ghost Point Diffusion Maps for solving elliptic PDE’s on Manifolds with Classical Boundary Conditions](<https://arxiv.org/pdf/2006.04002v3#page=30>) · arXiv 2006.04002v3 · Section 6, final open question, with Algorithm 5.1 on p. 25 and the semi-torus experiment on pp. 28–29, p. 30.

[Original formulation · June 2020 preprint, p. 25](<https://arxiv.org/pdf/2006.04002v1#page=25>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-239) · [All questions](../../../README.md)
