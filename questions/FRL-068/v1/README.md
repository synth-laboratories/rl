# How much data reveals the long-run variance of rewards?

FRL-068 · Revision 1 · Open question · Posed 9 Sept 2024 · [FrontierRL](https://frontierrltheory.com/questions/frl-068.html)

Markov chains › Long-run variance · One Markov trajectory · Mean absolute error

Correlated rewards can have more long-run variability than their one-step variance suggests. How much trajectory data is necessary to measure that variability?

## Formulation

Observe X₀,…,Xₙ and their values under an unknown function f taking values in [−1,1], along one trajectory of an unknown irreducible, aperiodic chain P on S ≥ 2 states. The record has n transitions, starts from any state and allows no resets. Let π be the stationary law and Dπ its diagonal matrix. Define Δ₁(P) as the minimum of vᵀDπ(I−P)v over Euclidean unit vectors of coordinate sum zero. The target κ(f) is the limiting variance per step of the sum of f along the trajectory. For a nonempty class, fix positive a and B and require Δ₁(P) ≥ a and ∥V∗∥₂ ≤ B, where V∗ has coordinate sum zero and solves (I−P)V∗ = f−π(f)1.

$$
\inf_{\hat\kappa}\sup_{P,f,X_0}\mathbb E|\hat\kappa-\kappa(f)|\le\varepsilon
$$

How many transitions n are necessary to reach mean absolute error ε uniformly over this class? Find lower bounds with explicit dependence on S, a, B and ε. The constraints on Δ₁ and the Poisson solution specify a uniform version of the authors’ question.

## What the evidence establishes

- **Agrawal et al. · 22 Sept 2024** · [Corollary 2.1.1, p. 10](<https://arxiv.org/pdf/2409.05733v2#page=10>) — For a tuned estimator on a fixed chain, the corollary reports a sample bound of order ε⁻²∥V∗∥₂²Δ₁⁻⁴. The analysis allows additional chain-dependent constants.
- **Agrawal et al. · Jul 2024** · [Theorem 4.3 and Section 6, p. 9, p. 6](<https://raw.githubusercontent.com/mlresearch/v235/main/assets/agrawal24a/agrawal24a.pdf#page=6>) — The earlier policy-evaluation method achieves inverse-sample mean square error up to logarithms using two independent trajectories.
- **Song & Berg · 6 Aug 2024** · [Theorem 3, p. 24](<https://arxiv.org/pdf/2408.03024v1#page=24>) — A weighted spectral estimator of long-run variance is strongly consistent for reversible chains under geometric ergodicity and the paper’s tuning assumptions.

The target includes correlations across time. Estimating the stationary variance of one observation uses a different functional.

## Source

Shubhada Agrawal, Prashanth L. A., Siva Theja Maguluri · [Markov Chain Variance Estimation: A Stochastic Approximation Approach](<https://arxiv.org/pdf/2409.05733v2#page=25>) · arXiv 2409.05733v2 · Section 6, first direction, p. 25.

[Original formulation · Sep 2024 preprint, p. 24](<https://arxiv.org/pdf/2409.05733v1#page=24>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-068) · [All questions](../../../README.md)
