# Scope of the stability results

## What the question requires

The schedule in the uniform question can depend on the game. It must succeed for all feasible starts. In the simultaneous formula the answer stays negative even if the schedule sees the start and adapts at every iteration. Under alternating updates the second gradient is evaluated at the intermediate pair. It too must be stable. We use one common step for the two gradients.

The scalar example allows any disturbance gain in the open stable interval. Its initial running coefficient after fixing that gain can be negative. The minimizing controller has finite worst-case cost, including against arbitrary disturbance sequences. The question does not impose the additional projected domain of the nested algorithm. We treat a controller unstable against the zero disturbance as failing the finite worst-case condition.

## Formal claims

* The first game has variance one and feedback gains $k,\ell$ with $z=-\ell/2$. The development sums the geometric cost, differentiates the closed form with respect to both original gains, proves unilateral inequalities, and shows that the only stable stationary pair is zero. The storage inequality for general disturbance sequences and the game-theoretic interpretation are in the manuscript.
* The strip estimates give both a lower bound on the outward motion and a displacement bound. For arbitrary real step sequences satisfying the simultaneous recursion and nonnegativity, the proof charges every stable prefix against its initial cubed margin. The headline theorem rules out convergence on any trajectory that stays stable. The separate overspending lemma gives a finite violation. Another theorem supplies a feasible start defeating any proposed first positive step in all three orders. A stable local step halving the margin and an exact pair of opposite changes under different orders are also checked.
* In the spectral family, the finite argument uses the controller recurrence and the disturbance multipliers for controller-first updates through the crossing of penalty $4$. The proof extracts a small set of multipliers unless the margin contracts repeatedly, bounds the omitted product, and then uses a lower bound for residuals on smaller subsets. It proves the ninth-power necessity inequality for two specified weights and eigenvalues with the prefix penalty written directly as products. The general theorem assumes the stated finite subset residual inequalities. No general polynomial approximation theorem or spectral theorem is imported as a conclusion.

## Limits

The positive line-search construction, exact half-margin threshold, flow and natural-gradient conclusions, open perturbation and coupled examples, general degree cutoff at $2$, attainability, switched-order exponent and Chebyshev family require the prose arguments. The proof file does not certify those claims. The exact arithmetic rule may require arbitrarily high precision. In the nonzero-coupling extension the initial margin is fixed before the coupling is made small. We leave open a fully adaptive controller-first theorem for general games. Human review and priority assessment are pending.
