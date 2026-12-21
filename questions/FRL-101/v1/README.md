# Can optimistic gradient descent compete with nonconvex proximal maps?

FRL-101 · Revision 1 · Open question · Posed 13 Nov 2026 · [FrontierRL](https://frontierrltheory.com/questions/frl-101.html)

Optimization › Online game dynamics · Convex online losses · Proximal regret

An online learner may wish to rule out improvements from changing each action according to the same proximal map. Ordinary gradient descent has a regret guarantee across all such maps. Can its optimistic variant match that scope?

## Formulation

Let X be a nonempty compact convex subset of Euclidean space. On round t the learner plays xₜ and receives gₜ=∇ℓₜ(xₜ) for a differentiable convex loss ℓₜ, with ‖gₜ‖₂ bounded by G. Optimistic gradient descent starts with w₀ in X and g₀ = 0. It projects wₜ₋₁ − ηₜgₜ₋₁ onto X to play xₜ and projects wₜ₋₁ − ηₜgₜ onto X to obtain wₜ. For any proper lower semicontinuous objective f on X, allowed to take the value +∞, let p_f be a fixed selection of a minimizer of f(y) + ‖y − x‖₂²/2 over y in X at each x.

$$
\sup_{f,p_f}\sum_{t=1}^T\bigl[\ell_t(x_t)-\ell_t(p_f(x_t))\bigr]=o(T)
$$

For every such X and G, can positive, nonincreasing step sizes guarantee that the displayed regret is sublinear uniformly over all bounded-gradient convex loss sequences? The step rules can use bounds and past gradients. The question concerns the full family of objectives and selections.

## What the evidence establishes

- **Cai et al. · 13 Nov 2026** · [Theorem 1, p. 11](<https://arxiv.org/pdf/2511.01852v3#page=11>) — Ordinary online gradient descent attains O(√T) uniformly over proper lower-semicontinuous objectives and their proximal selections on a bounded domain with bounded gradients.
- **Cai et al. · 13 Nov 2026** · [Theorem 3, p. 17](<https://arxiv.org/pdf/2511.01852v3#page=17>) — For convex comparator objectives, the optimistic method has a regret bound in terms of how much consecutive loss gradients change.
- **Cai et al. · 13 Nov 2026** · [Theorem 4, p. 18](<https://arxiv.org/pdf/2511.01852v3#page=18>) — In smooth convex games, using optimistic gradient descent for every player with a fixed step chosen for the horizon gives each player O(T¹⁄⁴) regret against convex proximal comparators.
- **Soleymani et al. · 3 Dec 2026** · [Theorem 4.1 and Corollary 4.3 on p. 7, p. 6](<https://arxiv.org/pdf/2609.09466v3#page=6>) — Ordinary projected gradient descent has O(√T) regret against deviations whose displacement is the gradient of a smooth potential with bounded oscillation and uniformly bounded smoothness.

The benchmark is one fixed Euclidean proximal map evaluated at the actual sequence of actions. Self-play assumptions and benchmarks restricted to convex comparator objectives give different guarantees.

## Source

Yang Cai, Constantinos Daskalakis, Haipeng Luo, Chen-Yu Wei, Weiqiang Zheng · [Proximal Regret and Proximal Correlated Equilibria: A New Tractable Solution Concept for Online Learning and Games](<https://arxiv.org/pdf/2511.01852v3#page=17>) · arXiv 2511.01852v3 · Section 4, Remark 6, p. 17.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-101) · [All questions](../../../README.md)
