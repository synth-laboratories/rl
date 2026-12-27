# Exercise · Verifying a long computation with an exact planner

A claimed transition takes $2^j$ steps of a deterministic computation. A player names a midpoint, then a fair coin chooses which half of the claim to verify.

1. Explain why a true claim admits success probability one.
2. Prove by induction that a false claim succeeds with probability at most $1-2^{-j}$.
3. Choose a comparison action that strictly distinguishes the two cases.

## Answer key

**1.** Use the true midpoint. Both subclaims are then true. At level zero the local transition check accepts.

**2.** At least one subclaim must be false for every proposed midpoint. In that half the inductive failure probability is at least $2^{-(j-1)}$. The fair coin selects it with probability at least one half. Multiplication gives failure probability at least $2^{-j}$. The Lean source checks the recursively specified verifier's success bounds. [Lean source](lean/Solution.lean)

**3.** Take a sure comparison experiment with expected reward $1-2^{-j-1}$. It lies strictly between the bounds. The gap need not be inverse-polynomial, which explains the exact-oracle condition. The manuscript implements the verifier as a layered factored instance. [Manuscript §2](manuscript.md)

The local bound used in the induction is checked by this lemma.

```lean
theorem half_step : half_step_stmt := by
  intro S f n u
  rw [pow_succ, mul_two, Function.iterate_add_apply]
```
