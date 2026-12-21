# Can projected gradient find the best two-layer predictor?

FRL-165 · Revision 1 · Open question · Posed 10 Jun 2026 · [FrontierRL](https://frontierrltheory.com/questions/frl-165.html)

Optimization › Latent state estimation · Linear autoregressive training · Empirical optimality gap

A globally fitted two-layer predictor can approximate the Kalman state estimate. Can projected gradient training find a global fit while enforcing the same norm bounds?

## Formulation

Observe one input–output trajectory from xₜ₊₁=Axₜ+Buₜ+wₜ and yₜ=Cxₜ+vₜ. The inputs and noises are independent centered Gaussian sequences with positive definite covariances. The plant is observable with spectral radius at most one. The centered Gaussian initial state has the steady-state Kalman error covariance. For a fixed allowed hidden width h, fit H outputs starting at t from the preceding L inputs and outputs zₜ, using zeros at negative indices. The empirical loss is half the mean squared error of G₂G₁zₜ. In the feasible set G(h), both factors have squared Frobenius norm at most c₀. Use the trajectory and history conditions of Proposition 2, which ensure a full-rank input Gram matrix with high probability.

$$
(\widehat G_1,\widehat G_2)\in\mathcal G(h),\quad \mathcal L_R(\widehat G_1,\widehat G_2)-\min_{(G_1,G_2)\in\mathcal G(h)}\mathcal L_R(G_1,G_2)\le\epsilon
$$

Can perturbed projected gradient descent from a randomized feasible start reach the stated gap with high probability for any ε greater than zero? Euclidean projection onto the two factor balls and a finite-accuracy bound on gradient steps make the authors’ global-convergence question concrete. The fixed width is the inner optimization discussed in Section 4.2.

## What the evidence establishes

- **Sattar et al. · 29 Sept 2026** · [Proposition 2 and Appendix F, p. 24, p. 5](<https://raw.githubusercontent.com/mlresearch/v306/main/assets/sattar26a/sattar26a.pdf#page=5>) — The data supply a full-rank empirical design with high probability. The landscape analysis classifies ordinary critical points of the loss in the ambient factor space.
- **Zhu et al. · 5 Nov 2018** · [Theorem 3 for Problem (1), p. 5](<https://arxiv.org/pdf/1805.04938v2#page=5>) — With full-row-rank data, the unconstrained factorized loss has global minima and strict saddles as its only stationary points.
- **Lu et al. · May 2019** · [Theorem 1, p. 3](<https://faculty.sist.shanghaitech.edu.cn/zhaoziping/pubs/ZhaoLuHuangHong-ICASSP19-P-PGD.pdf#page=3>) — For coordinatewise box constraints, perturbed projected gradient reaches approximate second-order stationary points. Global empirical optimality over the two matrix norm balls requires a stronger conclusion.
- **Sattar et al. · 29 Sept 2026** · [Theorem 4, p. 6](<https://raw.githubusercontent.com/mlresearch/v306/main/assets/sattar26a/sattar26a.pdf#page=6>) — With the correct width, balanced full-rank target factors, and the theorem’s estimation conditions, a global fit recovers the Kalman state estimate up to a similarity transform and a finite-sample error.

The guarantee concerns projected iterates for this empirical prediction loss at fixed width. Finding a stationary controller for the true plant addresses a different objective.

## Source

Yahya Sattar, Sunmook Choi, Leo Maynard-Zhang, Yassir Jedra, Maryam Fazel, Sarah Dean · [Two-Layer Linear Auto-Regressive Models Estimate Latent States](<https://raw.githubusercontent.com/mlresearch/v306/main/assets/sattar26a/sattar26a.pdf#page=5>) · ICML 2026, PMLR 306 · Section 4.2, paragraph after Proposition 2, p. 5.

[Original formulation · June 2026 preprint, p. 7](<https://arxiv.org/pdf/2606.12691v1#page=7>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-165) · [All questions](../../../README.md)
