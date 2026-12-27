# Exercise · Distinguishing contraction from critical convergence

Suppose a scalar orbit satisfies $x_{k+1}=x_k-cx_k^3+O(x_k^5)$ near zero, with $c>0$ and small positive $x_0$.

1. Show that the orbit decreases to zero.
2. Estimate the change in $x_k^{-2}$.
3. Explain why a linear test alone misses this time scale.

## Answer key

**1.** For small positive $x_k$, the quotient $x_{k+1}/x_k$ is positive and below one. The limit must be zero because the decrease stays bounded below on a compact subinterval away from zero.

**2.** Expand $(1-cx_k^2+O(x_k^4))^{-2}$. Then $x_{k+1}^{-2}-x_k^{-2}=2c+O(x_k^2)$. Averaging gives $x_k^{-2}/k\to2c$, so $x_k\sim(2ck)^{-1/2}$.

**3.** The derivative at zero is one. The cubic correction sets the convergence scale. The manuscript realizes critical slow behavior in an exact prediction orbit. The checked universal boundary assembles the critical-included implication and the supercritical obstruction. [Manuscript §5](manuscript.md) · [Lean source](lean/Solution.lean)

Here is the checked assembly of the boundary equivalence.

```lean
theorem feedback_boundary : feedback_boundary_stmt := by
  intro m β C h lo hi
  constructor
  · intro u
    by_contra! e
    have z : 0 < β := lt_of_le_of_ne lo (by intro b; rw [← b,zero_mul] at e; linarith)
    exact unstable_not_universal lo hi (supercritical m β C h z hi e) u
  · intro e S _ _ D hβ a ha ho
    have p : Peak ((Fintype.card (Actions m):ℝ)-1) C := by simpa [Actions] using h
    exact critical_included _ _ D a C p (by rwa [hβ]) ha ho
```
