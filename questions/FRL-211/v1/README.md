# How early can a control certificate fail as the cost limit rises?

FRL-211 · Revision 1 · Open question · Posed 3 Aug 2026 · [FrontierRL](https://frontierrltheory.com/questions/frl-211.html)

Optimization › Gain-scheduled control · Finite grid of linear plants · Certified sublevel range

A feedback schedule can serve several different linear systems. A gradient test certifies convergence to the optimum, but the test can fail below the first cost level that brings another stationary point into the same sublevel component.

## Formulation

Take a positively weighted finite grid of discrete-time linear plants. Each plant uses state feedback with a convex combination of vertex gains K, and the grid-weighted Gram matrix of the interpolation weights is positive definite. Use the same interpolation weights for the plant matrices, and include the paper’s special case of distinct plants served by one common gain. Suppose a schedule stabilizes every grid plant. Let J be the grid-weighted infinite-horizon quadratic cost with common positive definite state and input penalties and initial second moment. Fix a minimizing schedule K*. Write J* for its cost and G_c for its connected component in J≤c. Let c† be the supremum of the levels c at which G_c contains no stationary point besides K*.

$$
\inf_{\text{admissible instances},\,K^*}\frac{c_\tau-J^*}{c^\dagger-J^*}>0
$$

The mismatch ratio τ(K) compares two gradients in the direction K−K*. Its numerator is the inner product with the gradient that uses the optimal closed-loop second moments, minus the inner product with the actual gradient. Its denominator is Q_H(K) from Eq. (7), the weighted sum over plants of tr[Σ_s* Δ_sᵀ(R+B_sᵀP_sB_s)Δ_s]. Here Δ_s is the deployed gain difference, Σ_s* is the summed state second moment at the optimum, and P_s is the value matrix under the current gain. Let cτ be the first level where the supremum of τ over G_c excluding K* reaches one, interpreted as an infimum. Does the cost fraction have a positive instance-independent lower bound? The ratio is defined here for finite c† strictly above J*.

## What the evidence establishes

- **Shakeri et al. · 3 Aug 2026** · [Assumption 1 and Theorems 1–2, p. 6](<https://arxiv.org/pdf/2608.02493v1#page=6>) — A uniform mismatch ratio below one certifies gradient dominance throughout the connected sublevel component. With a sufficiently small constant step, the cost converges linearly from every schedule in that component.
- **Shakeri et al. · 3 Aug 2026** · [Section 5, Figure 2 and the discussion on pp. 8–9, p. 9](<https://arxiv.org/pdf/2608.02493v1#page=9>) — In the separate comparison where two distinct plants must use one common gain, a numerical study locates failure of the certificate at about 47 percent of the cost interval to the first competing stationary point in the component.
- **Shakeri et al. · 31 Mar 2026** · [Section III, Backward Stage Decomposition, p. 3](<https://arxiv.org/pdf/2603.29283v1#page=3>) — For a finite-horizon objective, the stage problems of a backward procedure are strongly convex in the vertex gains. The result concerns a different objective from the fixed schedule’s infinite-horizon cost.
- **Fujinami et al. · 31 Mar 2025** · [Theorem III.1, pp. 4–5, p. 5](<https://arxiv.org/pdf/2503.24371v1#page=5>) — With small plant heterogeneity and a simultaneous stabilizer costing at most eight times optimum, exact policy gradient on one common gain finds an ε-optimal iterate of the sample-average objective.

The plant parameter remains fixed during each rollout, and the cost averages over the design grid.

## Source

Shiva Shakeri, Péter Baranyi, Mehran Mesbahi · [Hidden Star-Convexity in Policy Optimization for Gain-Scheduled LQR: Extended Version](<https://arxiv.org/pdf/2608.02493v1#page=9>) · arXiv 2608.02493v1 · Section 5, discussion following Figure 2, and Section 6, p. 9.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-211) · [All questions](../../../README.md)
