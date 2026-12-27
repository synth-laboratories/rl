# Exercise · Separating models without leaving a safe set

Two models give probabilities $p,q$ of an event under a plan safe in both. Suppose their difference in absolute value is at least $g>0$.

1. Show that an empirical estimate within $g/3$ of $p$ is inconsistent with $q$ at tolerance $g/3$.
2. Explain why this test must use a common viable plan.
3. Why can a finite family admit a sequence of different tests?

## Answer key

**1.** If both discrepancies were at most $g/3$, the triangle inequality would give $|p-q|\le2g/3<g$. This is the checked proof. [Lean source](lean/Solution.lean)

```lean
theorem separated_test : separated_test_stmt := by
  intro p q z g hg h hp
  by_contra! hq
  linarith [(abs_sub_le p z q).trans (add_le_add hp ((abs_sub_comm _ _).trans_le hq))]
```

**2.** Before obtaining the event sample, either model could be true. The plan must be safe on every supported path in both. Otherwise information acquired after entry into an unsafe state comes too late.

**3.** A successful test can exclude a model. Recompute the common viable graph for the surviving models, where more safe tests may be available. In a finite family refinements terminate. The manuscript gives the statistical repetition and necessity arguments. [Manuscript §8](manuscript.md)
