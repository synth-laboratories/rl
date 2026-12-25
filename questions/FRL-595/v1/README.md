# Can an online linear off-policy TD method achieve bounded approximation error with finite variance?

FRL-595 · Revision 1 · Open question · Adapted from the formulation of 14 Mar 2015 · [FrontierRL](https://frontierrltheory.com/questions/frl-595.html)

Optimization › Off-policy TD · Linear function approximation · Approximation ratio and variance

Gradient TD methods converge off-policy with finite variance but can suffer arbitrarily large approximation error, while Emphatic TD controls the approximation ratio at the price of infinite asymptotic variance. Can any linear-time online off-policy TD update achieve all three guarantees simultaneously?

## Formulation

Consider a finite discounted Markov decision process with S states, discount γ in (0,1), target policy π, ergodic behavior policy μ with positive stationary distribution d_μ, and bounded importance ratios ρ(s,a)=π(a|s)/μ(a|s)≤ρ_max. Let Φ be any full-column-rank S×d feature matrix with row Euclidean norms at most one and let V^π be the true value vector. An online incremental off-policy linear TD algorithm observes a single stream of behavior transitions (sₜ,aₜ,rₜ,sₜ₊₁) with features φ(sₜ), φ(sₜ₊₁) and ratio ρ(sₜ,aₜ), maintains an O(d)-dimensional state vector updated in O(d) operations per step without knowledge of transitions or d_μ, and produces parameter iterates θₜ.

$$
\|\Phi\theta^\star-V^\pi\|_w\le C(M,\pi,\mu,\gamma)\inf_{\theta\in\mathbb{R}^d}\|\Phi\theta-V^\pi\|_w,\qquad \mathbb{E}[\|\Phi\theta_t-\Phi\theta^\star\|_w^2]=O(1/t).
$$

Does there exist an online O(d)-per-step off-policy linear TD algorithm that for every admitted (M,π,μ,γ,Φ) converges almost surely to a limit θ⋆ satisfying a feature-independent approximation ratio bound with respect to a positive weighting w determined by (M,π,μ,γ) alone, while maintaining uniformly bounded update second moments and O(1/t) mean-squared convergence rate?

## What the evidence establishes

- **Kolter · Dec 2011** · [Theorem 1 and Section 3, pp. 4–5, p. 4](<https://proceedings.neurips.cc/paper_files/paper/2011/file/fe2d010308a6b3799a3d9c728ee74244-Paper.pdf#page=4>) — Proves that the standard off-policy projected Bellman fixed point minimized by GTD and TDC can incur arbitrarily large approximation error relative to the best linear fit in the behavior-weighted norm.
- **Yu · Jul 2015** · [Theorem 1.1 and Section 4, pp. 3–5, p. 3](<https://proceedings.mlr.press/v40/Yu15.pdf#page=3>) — Establishes almost-sure convergence of Emphatic TD under off-policy linear function approximation while showing the follow-on trace can have infinite second moment.
- **Sutton et al. · 21 Apr 2015** · [Sections 6–7, pp. 21–25, p. 24](<https://arxiv.org/pdf/1503.04269v2#page=24>) — Shows Emphatic TD achieves a feature-independent approximation ratio of 1/(1−γ) in the emphatic weighting, while noting high and potentially infinite asymptotic variance as a central unresolved limitation.

The bound C(M,π,μ,γ) must not depend on the feature matrix Φ. Allowing O(d²) matrix inversions, replay buffers of growing size, or prior knowledge of the transition kernel falls outside the online O(d)-per-step model. Truncating emphasis restores finite variance only by giving up universal feature-independent contraction.

## Source

Richard S. Sutton, A. Rupam Mahmood, Martha White · [An Emphatic Approach to the Problem of Off-policy Temporal-Difference Learning](<https://arxiv.org/pdf/1503.04269v2#page=24>) · arXiv 1503.04269v2 · Section 7, Discussion and Conclusions, pp. 24–25.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-595) · [All questions](../../../README.md)
