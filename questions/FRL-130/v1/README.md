# Can a fast estimator attain the best error rate for sparse dynamics?

FRL-130 · Revision 1 · Open question · Posed 12 Sept 2022 · [FrontierRL](https://frontierrltheory.com/questions/frl-130.html)

Learning theory › Sparse system identification · One state trajectory · Frobenius parameter error

A system with few couplings has few parameters to learn, but an estimator that searches every possible pattern can be too slow. Can an efficient estimator exploit sparsity when the observed trajectory mixes slowly?

## Formulation

Observe one exact state trajectory x_0,…,x_T from x_0=0 and x_{t+1}=A_*x_t+w_t. The w_t are independent standard Gaussian vectors. The unknown d-by-d A_* is Schur stable and has at most s nonzero entries at unknown locations. Use a supplied upper bound M≥1 on its operator norm. There is no fixed distance between its spectral radius and one. Define r*(T,δ) as the infimum over all estimators of the uniform 1−δ confidence radius in Frobenius norm over this same d,s,M class. An efficient estimator uses a number of arithmetic operations polynomial in d, T and log(1/δ), including the cost of fitting the sparse coefficients.

$$
\|\widehat A-A_\star\|_F\le\widetilde O(r^\star(T,\delta))\quad\text{with probability at least }1-\delta
$$

For every such class and record length, can one polynomial-time procedure attain the confidence radius within polylogarithmic factors in d, T, M and 1/δ? The norm bound and confidence radius specify a comparison under the same model and loss. The guarantee allows any dependence on stability already present in the unrestricted statistical benchmark.

## What the evidence establishes

- **Fattahi et al. · 20 Apr 2019** · [Theorem 1, Equations 6–8, p. 7](<https://arxiv.org/pdf/1904.09396v1#page=7>) — With stability and incoherence, an ℓ₁ method identifies the unknown support of a sparse state-and-input model and bounds entrywise error. Its rate and sample threshold carry stability factors.
- **Basu & Michailidis · 30 Jul 2015** · [Proposition 4.1, with Propositions 4.2–4.3 on p. 26, p. 25](<https://arxiv.org/pdf/1311.4175v3#page=25>) — For a stationary stable Gaussian vector autoregression, Lasso attains a sparsity-dependent Frobenius rate with constants controlled by the dynamics’ spectral density.
- **Ziemann et al. · 16 Jun 2024** · [Proposition 6.1, Equations 6.10–6.11, p. 31](<https://arxiv.org/pdf/2309.03873v2#page=31>) — Least squares over sparse supports attains a sparsity-dependent rate in a scalar autoregression under a covariance norm. The optimization ranges over all candidate supports.
- **Yuan & Ding · 29 Sept 2026** · [Theorem 3.3, with the VAR specialization in Section 3.3 on p. 6, p. 5](<https://raw.githubusercontent.com/mlresearch/v306/main/assets/yuan26a/yuan26a.pdf#page=5>) — Efficient iterative sparse methods achieve a finite-sample rate for stable Gaussian autoregressions. The bound retains explicit mixing and covariance-conditioning terms.

Knowing the support or imposing a fixed uniform bound on the mixing rate changes the problem.

## Source

Anastasios Tsiamis, Ingvar Ziemann, Nikolai Matni, George J. Pappas · [Statistical Learning Theory for Control: A Finite-Sample Perspective](<https://georgejpappas.org/papers/J149.pdf#page=27>) · IEEE Control Systems 43(6), 2023 · Open Problem 5, Learning With Structure and Regularization, printed p. 93, p. 27.

[Original formulation · September 2022 preprint, p. 24](<https://arxiv.org/pdf/2209.05423v1#page=24>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-130) · [All questions](../../../README.md)
