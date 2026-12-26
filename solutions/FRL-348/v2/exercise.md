# Exercise · A sign reversal on a lightly sampled arm

Fix $K\ge2$ and $T=(K+1)m$ for a positive integer $m$. The learner spends $T$ observations on unit-variance Gaussian arms and reports a vector of signs. Let $P_0$ have all means $+1$, and let $P_i$ have mean $-1$ on label $i$ and $+1$ elsewhere. Under a comparison law $Q$, give every label drift $+\lambda$ for the first $Km$ rounds, where $\lambda=(K-1)/(K+1)$. Then reverse the drift on a label $I$ of smallest prefix count, with a fixed tie order. [Manuscript §4](manuscript.md#4-why-adaptation-has-a-price-even-with-two-arms) · [First version, hypercube converse](https://github.com/synth-laboratories/rl/blob/d8347fef2078cec4c614f9e6da65c0692546fd75/solutions/FRL-348/v1/manuscript.md#4-uniform-hypercube-lower-bound-and-minimax-ceiling-theorem-2) · [Degenne, §2](https://proceedings.mlr.press/v195/degenne23a/degenne23a.pdf#page=4)

1. Show that on a path with $I=i$, the sum of squared conditional mean differences between $Q$ and each of $P_0,P_i$ is at most $4KT/(K+1)^2$. Explain why the two comparisons use different portions of the budget.
2. Use a single good event under $Q$ to change measure back to the fixed alternatives. Show that for any family of legal rules some fixed alternative has lower error exponent at most $2K/(K+1)^2$.
3. Why does this forbid a family that attains the pointwise optimum everywhere? Compute the optimal fraction when $K=2$.

## Answer key

**1. The prefix identifies an inexpensive reversal.** Some label has at most $m$ pulls in the $Km$-round prefix, by averaging. Compared with $P_0$, the only rounds with magnitude $1+\lambda$ of the difference are pulls of $i$ after the switch. There are at most $m$ such rounds. Compared with $P_i$, the rounds with that difference are pulls of $i$ before the switch. There are at most $m$ by the prefix count. Every other round has squared difference $(1-\lambda)^2$. Since $(1+\lambda)^2-(1-\lambda)^2=4\lambda$, the squared cost is bounded by
$$
T(1-\lambda)^2+4\lambda m
=T\left[(1-\lambda)^2+\frac{4\lambda}{K+1}\right]
=\frac{4KT}{(K+1)^2}.
$$

Lean uses the deterministic switch associated with each candidate $i$, on the prefix event where its count is at most $m$. In the checked proof below, `range_price` supplies $\lambda\ge0$ and the last algebraic identity, and `segment_cost` supplies the preceding count bound. The conclusion concerns the squared cost, so the Gaussian log-likelihood includes an additional factor of one half. [Lean source](lean/Solution.lean)

```lean
theorem reversal_cost : reversal_cost_stmt := by
  intro β Ω _ _ a i m ω hk h j hj
  obtain ⟨hl,_,_,_,he⟩ := range_price _ hk
  apply (segment_cost a i _ m ω _ hl.le h j hj).trans
  rw [← he]
  unfold budget
  push_cast
  apply le_of_eq
  field_simp
```

**2. Bound all the likelihood noise terms together.** For each fixed $P_j$, the log likelihood of $Q$ relative to $P_j$ is half its squared cost plus a martingale sum under $Q$. The conditional mean differences are predictable and have magnitude at most two. The sum therefore has variance at most $4T$. With $Q$-probability $1-o(1)$, all $K+1$ sums are at most $T^{2/3}$ in absolute value. The reported vector is wrong under $P_0$ or $P_I$ because their correct vectors differ. On the good event, each applicable likelihood ratio is at most $\exp(2KT/(K+1)^2+T^{2/3})$. Change measure separately on the error events for the fixed $P_j$ and sum their probabilities. This gives
$$
\sum_{j=0}^K p_{A,T}(P_j)
\ge (1-o(1))\exp\left[-\frac{2KT}{(K+1)^2}-T^{2/3}\right].
$$
One $j$ recurs infinitely often among maximizers of $p_{A,T}(P_j)$, which gives the asserted lower-limit exponent bound at a fixed instance. In Lean, `switch_pair` transfers masses on measurable prefix events using exponential tilting, and `price_converse` takes the subsequence of budgets $(K+1)m$. [Manuscript §4](manuscript.md#4-why-adaptation-has-a-price-even-with-two-arms) · [Verification scope](review/scope.md)

**3. Compare with the optimum on the fixed alternatives.** Every $P_j$ has $d=1$, so its pointwise optimum over consistent families is $1/2$. The converse forces a fraction at most $4K/(K+1)^2<1$ on one of them. For $K=2$ the fraction is $8/9$, achieved by sampling the arm with the smallest absolute cumulative reward. [Manuscript §§2–3](manuscript.md#2-a-rule-for-each-orthant)
