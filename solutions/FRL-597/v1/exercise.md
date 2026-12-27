# Exercise · From volume and entropy to the calibration exponent

Let $n$ be the number of ranks and $h$ the largest length. Set $\beta=773/1000$. Suppose $H,H_0$ satisfy
$
2\beta H-H_0\le \log n/4,\qquad H_0\le \log h,\qquad H\le \log n.
$

1. Eliminate $H_0$ and express an upper bound on $H$ using $\log n$ and $\log h$.
2. Combine that bound with $H\le\log n$ to prove $\log n+H\le(125/206)(2\log n+\log h)$.
3. Why must the denominator be checked before this gives a bound on the entropy ratio?

## Answer key

**1.** Divide by $2\beta$ to obtain $H\le(125/773)\log n+(500/773)\log h$.

**2.** Give the preceding bound weight $773/824$ and the bound $H\le\log n$ weight $51/824$. Adding gives $H\le(44/206)\log n+(125/206)\log h$. Add $\log n$ to both sides. The Lean proof uses the corresponding linear inequalities directly. [Lean source](lean/Solution.lean)

```lean
theorem interpolate : interpolate_stmt := by
  intro n h H H₀ a b c
  constructor <;> linarith only [a,b,c]
```

**3.** Division preserves the upper comparison if $2\log n+\log h>0$. This is an explicit premise of `gamma_bound`. The variational reduction that supplies the entropy premises for the rank game is credited to Noarov. [Manuscript](manuscript.md) · [Noarov, Theorem 5.1](https://arxiv.org/pdf/2612.31356v1#page=53)
