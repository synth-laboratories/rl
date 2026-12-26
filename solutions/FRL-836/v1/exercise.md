# Exercise · Why signed comparisons cost samples

A rank-based policy samples the arms with the largest empirical means until it reaches its budget. In the pathwise proof of its error bound, comparisons between arms move signed coefficients between the corresponding reward histories. The raw centered observations for one arm form a vector $z\in\mathbb R^T$. For an integer $1\le t\le T$, let $e_t$ have its first $t$ coordinates equal to $1/t$ and its other coordinates zero. Thus $\langle e_t,z\rangle$ is the mean of the first $t$ centered rewards.

1. For finitely many real coefficients $c_j$ and counts $t_j\in[u,T]$ with $u\ge1$, let $C=\sum_j c_j$, $H_v=\sum_{j:t_j>v}c_j$ and $\delta_v=1/v-1/(v+1)$. Derive the squared norm of $\sum_jc_je_{t_j}$ in terms of $C$, $H_v$ and $\delta_v$. Evaluate the formula for $e_1+e_2$ and $e_1-e_2$.
2. Suppose the winner starts with signed mass $-1$, has remaining mass $-R$, and the announced arm has initial mass at least $l$, where $l\le R\le1$. At one winner pull, the costs being charged to it are bounded by a common clock decrement times $H+(R-l)^2$, where $H$ is the sum of squared initial competitor masses and $H\le2l-l^2$. Show that the winner can pay both costs.
3. On an observed wrong-recommendation path, suppose the routed functional on all centered rewards has coefficient vector $a$ with $\|a\|^2\le V$ and $\langle a,z\rangle\ge S$ for deterministic positive bounds $V,S$. What minimum raw quadratic cost does this impose, even if $a$ depends on the observations?

## Answer key

**1. Compute the overlap before squaring the masses.** Because the common support has length $\min(t,s)$, $\langle e_t,e_s\rangle=1/\max(t,s)$. Expand the squared norm into ordered pairs. Start each overlap at $1/u$ and subtract $\delta_v$ when at least one count in the pair exceeds $v$. The pair mass removed at that step is $C^2-(C-H_v)^2=2CH_v-H_v^2$, giving
$$
\left\|\sum_j c_j e_{t_j}\right\|^2
=\frac{C^2}{u}-\sum_{v=u}^{T-1}\delta_v(2CH_v-H_v^2).
$$
Here $e_1=(1,0)$ and $e_2=(1/2,1/2)$. The norms squared are $5/2$ and $1/2$. In the difference example $C=0$, $H_1=-1$, so the subtracted term is negative. The checked identities are `PureExploration.signed_variance` and `PureExploration.direct_overlap_test`. [Manuscript §9.7](manuscript.md#97-exact-squared-norm-with-signed-coefficients)

**2. Use the same allowance for both costs.** The signed saving is $R(2-R)$. Subtracting $(R-l)^2$ leaves
$$
2l-l^2+2(1-R)(R-l)\ge 2l-l^2\ge H .
$$
The same calculation is checked in Lean. This is the proof of `PureExploration.winner_allowance` in the supplied namespace. The hypothesis `h` supplies $R-l\ge0$, and `k` supplies $1-R\ge0$.

```lean
theorem winner_allowance : winner_allowance_stmt := by
  intro R l H h k e
  unfold signedSaving
  nlinarith [mul_nonneg (sub_nonneg.mpr k) (sub_nonneg.mpr h)]
```

The clock comparisons in the proof assign full rounds and ordinary extra virtual increments to winner pulls. Exceptional expansions have a separate allowance. [Manuscript §9.8](manuscript.md#98-paying-for-the-negative-terms) · [Lean source](lean/Solution.lean)

**3. Apply Cauchy–Schwarz on the realized path.** We have $S^2\le\langle a,z\rangle^2\le V\|z\|^2$, so the cost $\|z\|^2/2$ is at least $S^2/(2V)$. This argument is valid separately on every path, allowing the coefficients to be chosen from the observed rewards. The manuscript then bounds the probability of this much energy using the law of the raw Gaussian batches, before any selection of paths. [Manuscript §9.9](manuscript.md#99-from-every-error-path-to-the-optimal-pointwise-rate) · [Verification scope](review/scope.md)
