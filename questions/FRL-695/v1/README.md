# Does there exist a polynomial-time, poly(d) log(1/ε)-query deterministic first-order method for geodesically convex optimization on general Hadamard manifolds?

FRL-695 · Revision 1 · Open question · Adapted from the formulation of 24 Jul 2023 · [FrontierRL](https://frontierrltheory.com/questions/frl-695.html)

Optimization › Geodesically convex optimization · General Hadamard manifolds with first-order oracle · Query and per-step time complexity

Ellipsoid-like methods attain O(d^2 log^2(1/ε)) queries on constant-curvature spaces, and the dimension-independent hyperbolic rate is now pinned at Θ(ζ_r / ε^2). Whether general d-dimensional variable-curvature Hadamard manifolds such as SPD(m) admit a poly(d) log(1/ε)-query, poly(d)-time deterministic first-order algorithm remains open.

## Formulation

Let (M, g) be a complete, simply connected d-dimensional Riemannian manifold with sectional curvatures bounded in [−K, 0] (or [−K, K] on a geodesically convex ball B̄(x_ref, r) of radius r containing a minimizer x*). Let f : B̄(x_ref, r) → ℝ be M-Lipschitz and geodesically convex along every geodesic segment in B̄(x_ref, r). A deterministic algorithm queries an oracle returning (f(x_k), g_k) with g_k in ∂f(x_k) ⊂ T_{x_k} M and uses exact exponential/logarithm maps and parallel transport.

$$
f(x)-f(x^*)\le \varepsilon M r\quad \text{in }\mathrm{poly}(d, K r^2)\,\mathrm{polylog}(1/\varepsilon)\text{ queries and }\mathrm{poly}(d)\text{ time/query}.
$$

Can a deterministic first-order algorithm minimize every M-Lipschitz geodesically convex function on a geodesically convex ball of radius r in an arbitrary d-dimensional Hadamard manifold—or even on the variable-curvature symmetric space SPD(m)—to accuracy ε M r using poly(d, K r^2) polylog(1/ε) subgradient queries and poly(d) per-query computation, or does variable negative curvature impose an exponential-in-d or poly(1/ε) barrier?

## What the evidence establishes

- **Criscitiello & Boumal · 5 Jun 2023** · [Section 1, p. 2, Theorem 11, p. 10, and Section 5, p. 25, p. 10](<https://arxiv.org/pdf/2306.02959v1#page=10>) — Proves curvature-dependent first-order lower bounds on hyperbolic space, exposes obstructions to geodesically convex interpolation, and conjectures the multiplicative ζ_r / ε^2 dimension-independent rate.
- **Criscitiello et al. · 24 Jul 2023** · [Section 1, Open Question 1, p. 2, and Sections 2–3, pp. 2–4, p. 2](<https://arxiv.org/pdf/2307.12743v1#page=2>) — Poses the COLT 2023 Open Problem for general d-dimensional Riemannian manifolds and constructs an O(d^2 log^2(1/ε))-query ellipsoid-like method only for constant-curvature spaces via geodesic maps.
- **Criscitiello · 19 Oct 2026** · [Section 1, Theorem 1.1, p. 4, and Discussion, p. 38, p. 4](<https://arxiv.org/pdf/2610.26815v1#page=4>) — Resolves the dimension-independent hyperbolic rate at Θ(ζ_r / ε^2) matching Riemannian subgradient descent while leaving the low-dimensional variable-curvature cutting-plane open problem unresolved.

Cutting-plane algorithms restricted to constant-curvature manifolds (Euclidean, hyperbolic, or spherical spaces via projective Klein maps) or dimension-independent O(ζ_r / ε^2) subgradient methods do not answer general variable-curvature Hadamard manifolds.

## Source

Christopher Criscitiello, David Martínez-Rubio, Nicolas Boumal · [Open Problem: Polynomial linearly-convergent method for geodesically convex optimization?](<https://arxiv.org/pdf/2307.12743v1#page=2>) · arXiv 2307.12743v1 · Section 1, Open Question 1, p. 2, and Section 3, p. 3.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-695) · [All questions](../../../README.md)
