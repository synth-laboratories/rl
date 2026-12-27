# Exercise · A small set of scenarios can certify an upper margin

Let $I$ be a nonempty set of states and $h$ a real vector. At every $i\in I$, select one row and one scenario. Suppose all successors of the row stay in $I$ and each term satisfies $w_{ij}+h_j\le h_i+\lambda$.

1. Prove that no common vector can have margin greater than $\lambda$ even if only the selected scenarios are retained.
2. Explain the bound on the number of scenarios.

## Answer key

**1.** For a competing vector $x$, choose a state $i$ maximizing $x_i-h_i$ in $I$. For every successor $j$ in that row, $x_j-h_j\le x_i-h_i$, so $w_{ij}+x_j\le x_i+\lambda$. The margin at that row and scenario is at most $\lambda$. Lean selects the maximizing coordinate and combines the resulting inequality with a maximizing successor supplied by feasibility. [Lean source](lean/Solution.lean)

```lean
theorem obstruction : obstruction_stmt := by
  intro S A Z G l I a z h upper x m feasible
  obtain ⟨i, hi, best⟩ := exists_max_image I (fun j => x j - h j) upper.occupied
  obtain ⟨j, hj, step⟩ := feasible i (a i) (z i) (mem_image_of_mem z hi)
  have h1 := best j (upper.closed i hi hj)
  have h2 := upper.bound i hi j hj
  linarith
```

**2.** Keep the scenario selected at each state in $I$. Several states may select the same scenario, so there are at most $|I|\le n$. An attaining lower vector then shows that the selected scenarios give exactly the full optimum. [Manuscript §3](manuscript.md)
