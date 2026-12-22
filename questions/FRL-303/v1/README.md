# Can a fixed ensemble track near-linear beliefs for arbitrarily long horizons?

FRL-303 · Revision 1 · Open question · Posed 17 Mar 2026 · [FrontierRL](https://frontierrltheory.com/questions/frl-303.html)

Partial observability › Nonlinear Bayesian filtering · Discrete-time dynamics · Uniform posterior error

An ensemble Kalman filter uses a fixed number of simulated states to estimate what sensors imply about a hidden state. The available near-linear error bound grows with the number of updates.

## Formulation

In discrete time, fix an affine state map, a Gaussian prior, a linear sensor, positive-definite Gaussian process and observation noise covariances and an observation-magnitude bound. Each nonlinear state map in the model family lies within ε of the fixed affine map in sup norm and satisfies a common global Lipschitz bound, with ε in [0,1]. The true Bayesian filter μ_t and the perturbed-observation ensemble update (2.5) use the same prior and any common observation path satisfying the bound. Initialize the ensemble by N independent prior draws and write μ_t^N for its empirical law. Test functions φ have at most quadratic growth and satisfy |φ(x)−φ(y)| ≤ L|x−y|(1+|x|+|y|) for some L. The expectation is over the ensemble initialization and update noises, with the observation path fixed.

$$
\sup_{t\ge 0}\left(\mathbb{E}\left|\mu_t^N[\phi]-\mu_t[\phi]\right|^2\right)^{1/2}\le C_\phi(\varepsilon+N^{-1/2})
$$

Which additional verifiable model or true-filter stability conditions on a family containing genuinely nonlinear models imply the displayed error bound uniformly over time, ensemble size, perturbation size and every admissible bounded observation path? The constant may depend on the fixed prior, common model and observation bounds, the test function and the specified stability conditions. This extends the metric of Theorem 2.4 to infinite time as an editorial quantitative formulation of the authors' open direction.

## What the evidence establishes

- **Calvello et al. · 17 Mar 2026** · [Theorem 2.4, p. 13](<https://epubs.siam.org/doi/pdf/10.1137/25M1732544?download=true#page=13>) — Bounds the root-mean-square test-function error by a term linear in the model perturbation plus an inverse-square-root ensemble term at a fixed time. The constant grows with the horizon in the available analysis.
- **Moral et al. · 27 Jan 2026** · [Corollary 2.2 and Theorem 6.7, pp. 8 and 30, p. 8](<https://arxiv.org/pdf/2601.17392v2#page=8>) — Gives inverse-square-root time-uniform errors in covariance and gain for multivariate linear-Gaussian models, and in the ensemble mean under an additional contraction condition.
- **Cheng et al. · 20 Sept 2026** · [Theorems 2.3 and 2.6, pp. 8–9, p. 8](<https://arxiv.org/pdf/2609.23927v1#page=8>) — Bounds mean and covariance errors uniformly in time with high probability for a deterministic square-root update in the perfect-model linear-Gaussian setting.
- **Hoffmann et al. · 24 Nov 2026** · [Corollary 3.21, p. 33](<https://arxiv.org/pdf/2606.07729v2#page=33>) — Shows almost-sure exponential convergence in 2-Wasserstein distance to the true filter for a continuous-time linear detectable process with an infinite ensemble and possibly non-Gaussian initial laws.

The source separately asks how to remove the uniform bound on the conditioned observations. The formula uses the supremum of the time-indexed mean-square errors.

## Source

Edoardo Calvello, Pierre Monmarché, Andrew M. Stuart, Urbain Vaes · [Accuracy of the Ensemble Kalman Filter in the Near-Linear Setting](<https://epubs.siam.org/doi/pdf/10.1137/25M1732544?download=true#page=15>) · SIAM Journal on Numerical Analysis 64(2) · Section 3, future direction 6, p. 15.

[Earlier direction · Calvello et al. research note, p. 6](<https://arxiv.org/pdf/2503.16154v1#page=6>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-303) · [All questions](../../../README.md)
