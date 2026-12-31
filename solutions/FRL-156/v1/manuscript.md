# Exact action values need not identify the kernel for goal-dependent policies

## Disproof of FRL-156 v1

The observer knows the first action, but the reward on arrival and the discounted continuation enter its value only through their sum. We make that sum identical at two distinct destinations. Both kernels are deterministic. The single known continuation policy is randomized, goal-dependent and not optimal.

The question comes from Letcher, Fellows, Goldie, Richens, Foerster and Richardson, *Inverting the Bellman Equation: From Q-Values to World Models* ([arXiv:2606.21173v1](https://arxiv.org/pdf/2606.21173v1), Limitations and Theorem 6). [Version 2](https://arxiv.org/pdf/2606.21173v2) of 30 December 2026 still leaves the extension beyond unconditional policies open. We refute the universal claim as FRL-156 states it. Optimal goal-dependent policies on infinite state spaces are not settled here.

## Three states (Lean witness)

Index the coordinates −1, +1, 0 by 0, 1, 2 respectively. Take actions L, H, b (indices 0, 1, 2), discount γ = 1/2 and Gaussian width σ = 1. From every state L goes to −1 and H to 0. In P, b always goes to −1. In P′ it does too except from −1, where b goes to +1. These are goal-independent point masses and differ on exactly one row.

Write rᵢ = exp(−(xᵢ−g)²/2). Set

    G = {g : 0 < r₀−r₁ < r₂−r₀},     p_g = (r₀−r₁)/(r₂−r₀) on G.

Continuity makes G open. At g = −1/10 the three exponents are −81/200, −121/200 and −1/200. Thus r₁ < r₀ and r₀² < r₁r₂ since −81/100 < −61/100. AM–GM gives 2r₀ < r₁+r₂, so this goal lies in G. The denominator is positive and 0 < p_g < 1 throughout G.

On G play L at −1, H at 0, and H with probability p_g (otherwise L) at +1. Never play b. A deterministic fallback outside G completes the policy. The ratio on the open set is continuous; the finite state partition makes the policy jointly Borel measurable.

## Every first action, including b

Let V denote the return under the policy and F(x) = r_g(x) + V(x)/2. The loops give V(−1) = 2r₀ and V(0) = 2r₂. At +1,

    V(+1) = 2[(1−p_g)r₀+p_g r₂] = 4r₀−2r₁.

Consequently F(−1) = F(+1) = 2r₀ and F(0) = 2r₂. A forced first action has value F at its destination. All three rows of the action-value table are therefore (2r₀, 2r₂, 2r₀) in both models, even though b from −1 changes destination. At −1 switching from L to H strictly improves the value because r₂ > r₀. See [prior work](review/literature.md) for the finite optimal-policy result.

## Formal scope

`GoalValues.values_do_not_identify` negates `ValuesIdentifyKernel` in the finite one-dimensional subclass, enough to refute the universal claim. It checks injectivity, interior, policy and kernel constraints, inequality of kernels and the shared Bellman solution `qval`. `GoalValues.actionValue_unique` bounds the maximum absolute difference between two solutions for a fixed model by γ times itself, using normalization and nonnegativity. Hence any solution for P equals `qval`, and so does any solution for P′ on G. Empty state types give only vacuous uniqueness; the witness uses three states and three actions.

The return interpretation is in prose: rewards are bounded by one, so the tail after n rewards is at most 2·2⁻ⁿ. Conditioning on the first arrival gives the Bellman equation and uniqueness identifies the return. Uniqueness alone is not an existence theorem. The following extensions are also prose only.

## Real state space

Take S = ℝ. From every state let L land at −1, H at 0, and b at −1 under P or +1 under P′. At 0 play H, at +1 use the same mixture, elsewhere play L. These kernels depend only on the action; the policy uses Borel singletons. All arrivals lie in the original three points and the continuation never uses b. Thus the calculation of F is unchanged, and the same action-value triple holds at every real initial state although the b laws differ everywhere. This construction uses atomic laws, not densities.

## Five points: agreement for every real goal

Use states −2, −1, 0, 1, 2, width 1 and γ = 9/10. Three actions send every state to −2, 0 or 2 respectively; a fourth, b, sends every state to −1 in P and +1 in P′. At each even state play its own destination action forever. Writing r(x) = exp(−(x−g)²/2), an action to an even point x is worth 10r(x).

For g ≤ 0 let y maximize r over {−2,0}, breaking ties toward 0. At −1 go to 2. At +1 go to y with probability

    t = [r(−1)−r(1)] / [9(r(y)−r(2))],

and otherwise to 2. Indeed r(y)/r(−1) = exp(|g+1|−1/2) ≥ exp(−1/2), whereas r(2)/r(−1) = exp(3g−3/2) ≤ exp(−3/2). Since 9(exp(−1/2)−exp(−3/2)) > 1 (use 2 < e < 4), the denominator exceeds r(−1). The numerator lies in [0,r(−1)], so this is a valid mix, including t = 0 at g = 0.

Now γ[V(+1)−V(−1)] = 9t[r(y)−r(2)] = r(−1)−r(1). Thus r+γV agrees at both b destinations. For g > 0 reflect the rule for −g, negating states and even destinations; Gaussian symmetry preserves the equality. All cases are Borel and no continuation uses b. The other actions have identical even destinations, proving equality for every first action, state and real goal. This is a separate example, not an enlargement of G for the three-state policy.
