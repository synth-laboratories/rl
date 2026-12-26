# Exercise · Why the likelihood can stop counting an arm

Consider the three-mean Bernoulli reservoir with means $1/2+\Delta,1/2,1/2-\Delta$ and respective fractions $p,1-2p,p$, where $0<p\le1/4$. Write $\Delta=\tfrac12\tanh\lambda$ and use a positive integer $k$ with $\lambda^2k=1$. Under the reference experiment each observation is an independent fair sign. For one arm with $n$ pulls and sign sum $S$, the mixture likelihood ratio is
$$
L(n,S)=1-2p+2p\exp(-n\log\cosh\lambda)\cosh(\lambda S).
$$
Let $m=\min(n,k)$, let $s$ be the first $m$ signs summed, and put $V(m,s)=s^4-6ms^2+3m^2+2m$. [Manuscript §2](manuscript.md#2-a-likelihood-bound-under-one-common-experiment)

1. Check that $m-s^2$ and $V(m,s)$ have conditional mean increment zero at a pull of this arm before the cap. Why does this still hold at a deterministic terminal budget when the learner chooses arms adaptively?
2. At $n\ge k$, reduce
   $$
   \lambda^2(k-s^2)+\lambda^4\{V(k,s)+15k^2\}
   $$
   to a completed square in $s^2/k$. Use it to bound $-\log L(n,S)$ regardless of the signs after the cap.
3. For $k_j=4^j$ and a positive integer $n$, evaluate $\sum_{j\ge0}\min(n,k_j)^2/k_j$ in terms of $n$ and the largest $k_j$ at most $n$. Explain how its bound can be used for all arms at once.

## Answer key

**1. Average the two next signs.** For a fair sign $X$ one has $\mathbb E(s+X)^2=s^2+1$ and $\mathbb E(s+X)^4=s^4+6s^2+1$. Substituting $m+1$ and these moments preserves both expressions. Pulling another arm or pulling this arm after the cap leaves its stopped statistics unchanged. At any step the selected label is determined by the past and the learner's seed, so the observation has the same fair conditional law. Both polynomials start at zero and retain mean zero at the budget. Lean uses this local average in `Reservoir.stoppedMean` and propagates it through the decision tree in `Reservoir.optional`. [Lean source](lean/Solution.lean)

**2. Use the unchanged middle component.** Put $u=s^2/k$. The expression is $u^2-7u+19+2/k=(u-7/2)^2+27/4+2/k$. It is at least $4$. The likelihood is at least $1-2p$, so $-\log L\le-\log(1-2p)\le4p$. Multiplying the completed square by $p$ dominates this cost even if the arm is tested further. The proof below is `Reservoir.capPoly`. The hypothesis `he` sets the scale and `hk` makes the final term nonnegative. [Manuscript §2.1](manuscript.md#21-what-a-partially-tested-arm-can-cost) · [Lean source](lean/Solution.lean)

```lean
theorem capPoly : capPoly_stmt := by
  intro t k s hk he
  have h : value t k s + 15*t^4*k^2 =
      (t^2*s^2-7/2)^2 + 27/4 + 2*t^4*k := by
    unfold value fourth
    linear_combination (18*(t^2*k+1)+1-6*t^2*s^2) * he
  rw [h]
  linarith [sq_nonneg (t^2*s^2-7/2), show 0 ≤ 2*t^4*k by positivity]
```

**3. Sum on either side of the count.** If $k$ is the largest scale at most $n$, the terms through $k$ sum to $(4k-1)/3$ and the terms above it sum to $n^2/(3k)$. Since $k\le n\le4k$, the inequality $(n-k)(4k-n)\ge0$ gives $4k+n^2/k\le5n$. Thus the sum is at most $5n/3$, with the bound also valid at $n=0$. On each terminal path the counts sum to $T$, so the total stopped-count cost over arms and scales is bounded by $5T/3$ before taking the fair expectation. [Manuscript §2.2](manuscript.md#22-adding-across-resolutions)
