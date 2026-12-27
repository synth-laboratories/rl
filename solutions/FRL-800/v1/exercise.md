# Exercise · Bias in a normalized particle weight

Let $n$ be the batch size, $p$ the target event mass, and $r\in[0,1]$ the conditional probability of selecting the event from the batch. Write the two weight totals as $n+u$ and $np+v$, so that $(n+u)r=np+v$. This identity also covers the all-zero case when both totals vanish.

1. Find a quadratic remainder after subtracting the terms linear in $u,v$ from $n^2(r-p)$.
2. Bound its absolute value in terms of $u^2,v^2$.
3. Explain what happens after averaging if both $u,v$ are centered and their second moments grow at most linearly in $n$.

## Answer key

**1.** Rearrange to $n(r-p)=v-ur$. Multiplying by $n$ and using the identity again in the correction gives $n^2(r-p)-nv+npu=u^2r-uv$.

**2.** Since $0\le r\le1$, the term $u^2r$ lies between zero and $u^2$. The comparison $2|uv|\le u^2+v^2$ gives an absolute bound of $3u^2/2+v^2/2$. Here is the checked argument, with `Prob r` denoting the interval condition. [Lean source](lean/Solution.lean)

```lean
theorem ratio_remainder : ratio_remainder_stmt := by
  intro n p u v r h hr
  have he : n^2*r + (-n)*v + (n*p)*u + (-(n^2)*p) = u^2*r-u*v := by
    linear_combination (n-u)*hr
  rw [he, abs_le]
  have hl := mul_nonneg (sq_nonneg u) h.1
  have hu := mul_le_mul_of_nonneg_left h.2 (sq_nonneg u)
  constructor
  · nlinarith only [hl,sq_nonneg (u-v),sq_nonneg u]
  · nlinarith only [hu,sq_nonneg (u+v)]
```

**3.** The linear corrections cancel in expectation. The expected quadratic remainder is order $n$, so dividing by $n^2$ gives bias of order $1/n$. This controls the averaged output law, whose error can be smaller than a typical batch fluctuation. [Manuscript](manuscript.md)
