# Exercise · A smaller second batch and a larger exponent

The two-batch Bernoulli rule takes \(n=\lfloor T/(2K)\rfloor\) pilot observations per arm. It chooses a lowest pilot count \(h\), lets \(W\) be the second-largest count and sets \(s=\lfloor W/[4(K-1)]\rfloor\). The intended totals are \(2n-(K-1)s\) for \(h\) and \(2n+s\) for each other arm. The rule ignores leftover observations in the final empirical comparison. [Manuscript §§1–3](manuscript.md#1-results)

1. At \(K=3\) and \(T=75\), the pilot counts are \(9,8,1\) in label order. Find the intended totals and the number of leftover pulls. Prove for general \(K\ge3\) that the intended totals sum to \(2Kn\) and each is at least \(7n/4\).
2. Let \(J>0\) be the equal-weight pair cost for the best and second-best means. For a fixed instance the proof gives a finite-budget upper bound proportional to \((n+1)e^{-2nJ}R^n\) with \(0<R<1\). Derive its implication for the error exponent and compare it with \(J/K\).
3. Compute the actual errors at \(T=7\), with means \(1/10,1/10,1/5\) and empirical ties in favor of the earliest label. Give the leftover pull under equal allocation to label one. Which rule has lower error?

## Answer key

**1. Charge every added pull to the shortened arm.** Here \(n=12\), \(W=8\) and \(s=1\). The intended totals are \(25,25,22\), leaving three pulls. In general the \(K-1\) additions of \(s\) cancel the single subtraction of \((K-1)s\). Also \(W\le n\) gives \(4(K-1)s\le n\). Thus the shortened total is at least \(7n/4\), and every other total is at least \(2n\). [Lean schedule](lean/Solution.lean)

**2. Take the exponent at the fixed instance.** The logarithm of the polynomial prefactor divided by \(T\) tends to zero. Since \(n/T\to1/(2K)\), the error exponent is at least
\[
\frac{2J-\log R}{2K}=\frac{J}{K}+\frac{-\log R}{2K}>\frac{J}{K}.
\]
Lean uses a `Balance` value to supply the pair cost and equalizing tilt. The theorem `gain_open` bounds the certificate factor strictly between zero and one. The following proof applies `Real.log_neg` to that interval and substitutes into `exponentFactor`. The budget scaling and comparison with the exact equal allocation rate come in `adaptive_exponent` and `strict_gain`. [Lean source](lean/Solution.lean) · [Manuscript Eq. (11)](manuscript.md#31-a-three-arm-inequality)

```lean
theorem factor_strict : factor_strict_stmt := by
  intro a b hb B d hd
  have q := gain_open hb B hd
  unfold exponentFactor
  linarith [Real.log_neg q.1 q.2]
```

**3. Enumerate by the winning arm's two draws.** The true winner is label three. The pilot rule has \(n=1\) and \(s=0\), so its recommendation uses two draws per arm. Equal allocation uses \(3,2,2\). If label three has zero successes it loses. With one or two successes it wins precisely when both other empirical means are strictly smaller. The two relevant binomial probabilities for label three are \(8/25\) and \(1/25\). Writing \(F_m(k)=\Pr(\operatorname{Bin}(m,1/10)\le k)\), the two success probabilities are
\[
\frac8{25}F_2(0)^2+\frac1{25}F_2(1)^2
\quad\text{and}\quad
\frac8{25}F_3(1)F_2(0)+\frac1{25}F_3(2)F_2(1).
\]
Subtracting from one gives errors \(187711/250000\) and \(1771243/2500000\), respectively. Equal allocation has the lower error at this budget. The two-batch guarantee compares the asymptotic exponents. [Verification scope](review/scope.md)
