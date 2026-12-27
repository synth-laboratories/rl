# Exercise · When pooling leaves a Bellman moment unchanged

At a given depth, let $C$ be the matrix of state indicators and $L$ a nonnegative row-stochastic pooling matrix. Every state field on the sampled rows has form $Cu$. Assume pooling must preserve every such field, so $LC=C$.

1. Explain why $L$ can mix only rows at the same state.
2. If $L^T$ is nonexpansive in Euclidean norm, prove that the column sums of $L$ are one.
3. Why does algebraic conservation alone leave a statistical condition?

## Answer key

**1.** The entry in an off-state column of $LC$ is a sum of nonnegative weights. It must be zero by the corresponding entry of $C$. Hence each weight assigned to a different state is zero. Conversely, mixing only within a state preserves its indicator.

**2.** Apply nonexpansiveness to the vector of ones. The squared norm of the column sums is at most the number of rows. Their sum equals that number because the rows sum to one. Subtracting one from each gives a sum of squares at most zero, so each column sum is one. See the checked `pooling_norm_iff`. [Lean source](lean/Solution.lean)

**3.** If pooling weights depend on a current innovation, their weighted product with it can have a nonzero conditional mean. The manuscript chooses the weights predictably and then uses centered innovations in the conserved moment. [Manuscript §5](manuscript.md)

The checked norm criterion includes both directions of part 2.

```lean
theorem pooling_norm_iff : pooling_norm_iff_stmt := by
  intro I fi P hp
  constructor
  · intro h
    have key := h (fun _ => 1)
    simp only [propagate,mul_one,one_pow] at key
    let c := fun j => ∑ i, P i j
    have total : (∑ j, c j) = ∑ _ : I, (1:ℝ) := by
      unfold c
      rw [sum_comm]
      exact sum_congr rfl fun i _ => (hp i).2
    have zero : ∑ j, (c j - 1)^2 = 0 := by
      apply le_antisymm _ (sum_nonneg fun _ _ => sq_nonneg _)
      simp_rw [sub_sq,one_pow,mul_one,sum_add_distrib,sum_sub_distrib,← mul_sum,total]
      change ∑ j, c j ^ 2 ≤ ∑ _ : I, (1:ℝ) at key
      linarith
    intro j
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp
      ((sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp zero j (mem_univ _)))
  · intro h w
    have step (j : I) : (propagate P w j)^2 ≤ ∑ i, P i j * w i ^ 2 :=
      second_mean (fun i => P i j) w ⟨fun i => (hp i).1 j,h j⟩
    apply (sum_le_sum (s:=univ) (fun j _ => step j)).trans_eq
    rw [sum_comm]
    exact sum_congr rfl fun i _ => by rw [← sum_mul,(hp i).2,one_mul]
```
