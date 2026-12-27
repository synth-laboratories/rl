# Exercise · A finite typical escape time with infinite mean

Let $\tau$ be an integer-valued first passage time from a fixed positive pure kick. Suppose $\Pr(\tau>n)\sim c/\sqrt n$ for $c>0$.

1. What does the tail say about almost-sure passage?
2. Evaluate the order and leading constant of the truncated mean.
3. Why does convergence of the scaled escape-time distribution alone leave the mean unresolved?

## Answer key

**1.** The tail tends to zero, so passage occurs almost surely.

**2.** Sum the indicators of $\tau>j$ for $0\le j<n$. This gives $\mathbb E[\min(\tau,n)]=\sum_{j=0}^{n-1}\Pr(\tau>j)\sim 2c\sqrt n$. Thus the untruncated mean is infinite. The checked `age` recurrence sums the finite survival charge, and `critical_escape` checks divergence of this charge under the stated critical law. [Lean source](lean/Solution.lean)

**3.** Very late passages can carry substantial expectation even if their probabilities are small. For this reason the distributional extension to mixed and Gaussian kicks does not automatically extend the moment conclusions. [Manuscript §6](manuscript.md)

The Lean definition makes the unit charge explicit.

```lean
def age (P : Law I) (Y : I → ℝ) (η ρ : ℝ) :=
  stopped P Y η ρ (fun _ => 1) (fun _ => 0)
```
