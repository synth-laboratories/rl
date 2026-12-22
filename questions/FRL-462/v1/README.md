# Can optimal policy value be estimated with sublinear data and polynomial accuracy cost?

FRL-462 · Revision 1 · Open question · Posed 19 Feb 2023 · [FrontierRL](https://frontierrltheory.com/questions/frl-462.html)

Learning theory › Contextual value estimation · Linear contextual bandit · Labeled sample complexity

Estimating the best achievable reward can be much cheaper than learning which actions achieve it. Beyond Gaussian contexts, the known sublinear sample guarantee is very costly at high accuracy.

## Formulation

Each round draws an i.i.d. context X and reward vector Y. The learner sees X, chooses one of K≥2 arms and observes its reward. For every arm a, E[Y(a)|X]=φ(X,a)ᵀθ∈[−1,1] for known d-dimensional features and unknown shared θ. Features are centered and sub-Gaussian, and noise Y(a)−φ(X,a)ᵀθ is sub-Gaussian and independent of X, with fixed norm bounds. Arm and arm-difference covariances are known; the average arm covariance has minimum eigenvalue at least a fixed positive ρ. For each arm and vectors v,u, E[(φᵀv)²(φᵀu)²] ≤ L E[(φᵀv)²] E[(φᵀu)²], with fixed L. Supply the joint moments E[∏ⱼ φ(X,aⱼ)ᵀvⱼ] for all unit vⱼ, arm tuples and degrees s≤t=max(K,⌈2C_K/ε⌉). Here C_K only depends on K and bounds the uniform polynomial approximation error to max on [−1,1]^K by C_K/m at degree m≥K. Let V*=E[maxₐ φ(X,a)ᵀθ].

$$
n=\widetilde O(\sqrt d\,\operatorname{poly}(K,1/\epsilon)\log(1/\delta)),\qquad \Pr(|\widehat V-V^*|\le\epsilon)\ge1-\delta
$$

For ε in (0,1) and δ in (0,1/e], can an estimator satisfy the displayed accuracy uniformly for every allowed instance using at most the stated number n of observed rewards? The polynomial exponents are independent of d, K, ε and δ, and the tilde hides only logarithmic factors. Constants may depend on the fixed distributional bounds. The 2021 workshop explicitly asks for this polynomial scaling with isotropic per-arm covariance; the 2023–24 general-covariance versions ask whether dependence can be improved and conjecture that the exponential accuracy cost is intrinsic. The displayed bound is the editorial positive alternative, using the context-moment access of Algorithm 1, Equation (2), with integer degree as in the proof of Corollary 3.5. The reward budget excludes the supplied moments. No computational-time bound is imposed. The learner may choose actions after seeing contexts.

## What the evidence establishes

- **Kong et al. · Aug 2020** · [Theorem 4, p. 6](<https://proceedings.mlr.press/v108/kong20b/kong20b.pdf#page=6>) — For the disjoint linear model with Gaussian contexts and known covariance, estimation of a Gaussian maximum attains sublinear dimension dependence.
- **Lee et al. · Jul 2021** · [Corollary 1 and Section 6, p. 5](<https://lyang36.github.io/icml2021_rltheory/camera_ready/75.pdf#page=5>) — In the isotropic per-arm covariance case, moment estimation already gives square-root dimension scaling with exponential accuracy dependence and the authors explicitly ask for polynomial dependence.
- **Lee et al. · Feb 2024** · [Corollary 3.5, p. 7](<https://openreview.net/notes/edits/attachment?id=oqbJSJHAIc&name=pdf#page=7>) — With well-conditioned average covariance and supplied projected moments, the general estimator retains square-root dimension dependence with an exponential factor in reciprocal accuracy.
- **Lee et al. · Feb 2024** · [Example 3.6 and Corollary 3.7, p. 7](<https://openreview.net/notes/edits/attachment?id=oqbJSJHAIc&name=pdf#page=7>) — For a one-coordinate signal of constant-sized magnitude and discrete features with a sign-reversed counterpart among the arms, a special polynomial gives polynomial reciprocal-accuracy dependence at fixed K.

Imposing Gaussian contexts, requiring only a comparison upper bound, or charging for acquisition of the supplied context moments changes the problem.

## Source

Jonathan N. Lee, Weihao Kong, Aldo Pacchiano, Vidya Muthukumar, Emma Brunskill · [Estimating Optimal Policy Value in Linear Contextual Bandits Beyond Gaussianity](<https://openreview.net/notes/edits/attachment?id=oqbJSJHAIc&name=pdf#page=7>) · TMLR 2024 · Section 3.2, discussion after Corollary 3.5 and Section 5, p. 12, p. 7.

[General-covariance conjecture · arXiv v1 (2023), p. 8](<https://arxiv.org/pdf/2302.09451v1#page=8>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-462) · [All questions](../../../README.md)
