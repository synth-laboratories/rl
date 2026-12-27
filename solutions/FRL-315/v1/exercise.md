# Exercise · A wrong recommendation has an energy cost

Consider the three-arm capped pair rule. Start each arm at observation length $q=4/7$, and choose a positive integer $n$. At each of $n+1$ rounds, sample the two highest empirical means for length $\delta=(2-q)/n$ each. Scores stop updating at observation length 2. Assume that the true best mean is $a$ and the other means are $b,c<a$, with $d=a-b$, $e=a-c$ and $H=d^{-2}+e^{-2}$.

1. Show that the pilot and all pairs use total time $32/7+2\delta$. Show how to realize the rule at the integer budget $T=16m+2$ for a positive integer $m$.
2. If the announced rival with mean $b$ and the true winner are both compared at observation length 2, show that a wrong order requires squared error energy of at least $d^2$. Here the energy on a tape is the sum, over its observed blocks, of the block length times the squared difference between the block mean and the true mean. Convert the bound to a dimensionless inequality using $H$.
3. Suppose a missed best label and a returning rival cannot be compared at their full counts. What is wrong with treating the observed means, conditional on their adaptive counts, as fresh independent Gaussian means?

## Answer key

**1. Rescale the pilot and the pairs together.** The total is $3q+2(n+1)\delta=q+4+2\delta=32/7+2\delta$. Take $n=5m$ and multiply all lengths by $7m/2$. Each pilot becomes $2m$ pulls and each pair uses one pull from each selected arm. The final round still costs two pulls even if a capped score ignores its new observation. The budget is $6m+2(5m+1)=16m+2$. The following proof is the checked `UniformRate.grid_integer` declaration in the supplied Lean namespace.

```lean
theorem grid_integer : grid_integer_stmt := by
  intro m hm
  have h : (m:ℝ) ≠ 0 := by positivity
  unfold capital unitTime
  push_cast
  refine ⟨by ring,?_,?_⟩ <;> field_simp <;> ring
```

**2. A direct comparison.** Let $x$ and $y$ be the empirical mean errors of the best arm and the announced rival. With totals 2, Jensen's inequality bounds their joint energy below by $2x^2+2y^2$. Wrong order gives $y-x\ge d$, and $2x^2+2y^2\ge(y-x)^2\ge d^2$. The other rival's energy is nonnegative, so the total energy $E$ satisfies $EH\ge d^2(d^{-2}+e^{-2})\ge1$. Lean checks both steps in `UniformRate.direct_loss` and `UniformRate.gap_direct`.

**3. Both the chosen counts and the scores depend on the tape.** Conditioning on a count can select histories with a particular ordering. The manuscript instead gives pathwise comparisons using previous omissions, then bounds events on the entire Gaussian prefix array. Lean's `UniformRate.capped_pairs` checks the energy inequality $EH\ge1$ for every wrong output on the normalized grid, including the cases that use earlier prefixes. The uniform error probability, including the prefactor below one, follows from the separate probability bounds in §§4–6. [Manuscript §§3–6](manuscript.md#3-the-three-arm-rule-and-its-error-events) · [Lean source](lean/Solution.lean) · [Formal scope](review/scope.md)
