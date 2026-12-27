# Exercise · A margin test for shared reward perturbations

For one policy and one state-action row, suppose the Bellman gap is $g+\sum_j c_j z_j$ with $|z_j|\le\rho$. The same vector is used in all rows.

1. Find the minimum gap over the box.
2. Explain why one can test every row separately, given that the perturbation vector is shared.
3. If every nominal gap is nonnegative, give the largest valid radius over all rows and parameter points.

## Answer key

**1.** Use $z_j=-\rho\operatorname{sign}(c_j)$ for each nonzero coefficient, with zero when the coefficient vanishes. The minimum is $g-\rho\sum_j|c_j|$. The Lean theorem `CommonPolicies.worst_box` constructs this extreme choice in one direction. The other direction bounds each $|z_jc_j|$ by $\rho|c_j|$. [Lean source](lean/Solution.lean)

```lean
theorem worst_box : worst_box_stmt := by
  intro J _ c g ρ h
  rw [mul_sum]
  constructor
  · intro ok
    have e := ok (fun j => extreme ρ (c j)) (fun j => (extreme_attains ρ (c j) h).1)
    simp_rw [fun j => (extreme_attains ρ (c j) h).2, sum_neg_distrib] at e
    linarith
  · intro b z hz
    have lower : -(∑ j, ρ * |c j|) ≤ ∑ j, z j * c j := by
      rw [← sum_neg_distrib]
      refine sum_le_sum fun j _ => ?_
      have k : |z j * c j| ≤ ρ * |c j| := by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (hz j) (abs_nonneg _)
      exact (abs_le.mp k).1
    linarith
```

**2.** Robust optimality needs each row to pass for every vector. A single offending row at a single vector disproves it, even if other rows would fail at different vectors.

**3.** Take the infimum of $g/\sum_j|c_j|$ over nonzero denominator cases. Each such ratio gives a closed upper constraint, so the infimum itself is feasible even when no row attains it. When there are no such cases the radius is unbounded. [Manuscript §5](manuscript.md)
