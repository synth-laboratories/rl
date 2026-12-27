# Exercise · From fair marks to uniform nonempty updates

In a finite binary-action discounted MDP, fix a policy $\pi$. Let $I$ be its set of strictly improvable states, $s=|I|>0$, and let $N$ be the number of states. At each tick mark every state independently with probability $1/2$. Switch the marked members of $I$ simultaneously, using the value of $\pi$ for every comparison. [Mansour and Singh, §5](https://arxiv.org/pdf/1301.6718v1#page=5) · [Manuscript §2](manuscript.md#2-representation-and-timing)

1. For each subset $U\subseteq I$, count the full masks that switch exactly $U$. Explain why a resulting policy determines $U$ uniquely.
2. Compute the probability that $U\ne\varnothing$ is the first successful subset after any number of empty ticks. Explain what happens when $I=\varnothing$. Derive the first-step recursion for the expected number of policy changes.
3. Suppose for each integer $d\ge3$ one model has at most $A d^2$ states and $\Pr\{T\ge 140m(2^d-2)\}\ge1-2^{-d}$ with $m=64(d+64)$. Prove that no polynomial in the state count bounds $\mathbb E T$ on the family.

## Answer key

**1. Count the unconstrained mask bits.** On every state in $I$ the new action differs from $\pi$ exactly when the state is marked. At every other state the policy retains its action. A prescribed $U$ fixes the $s$ bits on $I$ and leaves $N-s$ bits free, giving $2^{N-s}$ masks. Comparing the old and new policies recovers $U$, since each state has exactly two actions.

Lean uses a bijection to verify the same equality without naming $I$ explicitly. The assumption `h` says that $\rho$ is an outcome of some mask `a`. Toggling all bits where `a` is true sends masks for $\rho$ to masks for the original policy. The bits outside $I$ do not affect either update. `toggle_match` gives the fibre correspondence and `toggle_twice` gives the inverse. Here is the checked proof. [Lean source](lean/Solution.lean)

```lean
theorem equal_fibres : equal_fibres_stmt := by
  intro S inst dec D π ρ h
  obtain ⟨a,_,rfl⟩ := mem_image.mp h
  apply card_bij' (fun m _ => toggle a m) (fun m _ => toggle a m)
  · intro m e
    exact mem_filter.mpr ⟨mem_univ _, (toggle_match D π a m).mpr (mem_filter.mp e).2⟩
  · intro m e
    refine mem_filter.mpr ⟨mem_univ _,(toggle_match D π a (toggle a m)).mp ?_⟩
    rw [toggle_twice a m]
    exact (mem_filter.mp e).2
  · exact fun m _ => toggle_twice a m
  exact fun m _ => toggle_twice a m
```

**2. Sum over the empty trials.** For any prescribed nonempty $U$, the probability of $j$ empty ticks followed by $U$ is $(2^{-s})^j2^{-s}$, since the policy remains fixed on empty ticks. Summing over $j\ge0$ gives $1/(2^s-1)$. If $I=\varnothing$, the policy is optimal and the count of future changes is zero. Otherwise let $\pi^U$ be the policy obtained by switching $U$. Then
\[
E(\pi)=\frac{1}{2^s-1}
       \sum_{\varnothing\ne U\subseteq I}\bigl(1+E(\pi^U)\bigr).
\]
Every nonempty update increases the value vector componentwise with a strict increase somewhere. There are finitely many policies, so this recursion terminates. [Verification scope](review/scope.md)

**3. Compare the mean to a fixed monomial.** A tail bound gives $\mathbb E T\ge 140m(2^d-2)(1-2^{-d})\ge2^d$ for $d\ge3$. For any $C\ge0$ and natural $k$, the proposed bound $CN^k$ is at most $CA^k d^{2k}$. Dividing by $2^d$ gives a quantity tending to zero. Every polynomial upper bound on positive integer $N$ is dominated by some such monomial. [Manuscript §6](manuscript.md#6-counting-changes) · [Lean source](lean/Solution.lean)
