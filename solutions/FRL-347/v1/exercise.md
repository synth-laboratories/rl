# Exercise · What a challenger pull reveals

Use the unit-variance Gaussian Top Two rule after one draw per arm. Write $N_i$ for the current counts, $B$ for the empirical-best leader and $C$ for the minimizing challenger. Pull $B$ when $N_B^2<\sum_{i\ne B}N_i^2$, and $C$ otherwise. The challenger score is
$
\frac{(m_B-m_i)^2}{2(1/N_B+1/N_i)}+\lambda\log N_i,\qquad \lambda\ge0.
$
The source rule uses $\lambda=0$. [Jourdan, equation (2.16)](https://pepite-depot.univ-lille.fr/LIBRE/EDMADIS/2024/2024ULILB011.pdf#page=62) · [Manuscript §§1–2](manuscript.md#1-the-precise-rule-and-the-answers)

1. At a challenger pull, prove $N_C\le N_B$. Use the two branches to prove $N_i\le1+\sqrt{\sum_{j\ne i}N_j^2}$ for each $i$ at every time.
2. Suppose all true means are distinct and each current estimate is within $d/4$ of its mean, where $d=\min_{i\ne j}|\mu_i-\mu_j|$. At a challenger pull with $N_C=s$, bound the selected score below by $sd^2/16$. If the largest empirical gap to $B$ is at most $D$, deduce a lower bound for each of the other counts in terms of $s,d,D,\lambda$.
3. At source round $n$ the rule uses $n-1$ previous pulls. If the last violation of correct leadership or the square-root count floor occurs at source round $K+t+1$, determine $N_0$. What happens if there are zero or infinitely many violations after initialization?

## Answer key

**1. Use the squared count of a single challenger.** When the strict balance inequality fails,
$
N_C^2\le\sum_{i\ne B}N_i^2\le N_B^2.
$
The counts are nonnegative, so $N_C\le N_B$. For the inductive invariant, the selected count increases by one. Before a leader increment its count is below the square root of the sum of the other squares. Before a challenger increment its count is at most the leader count, which is bounded by the corresponding square root. Each unchanged count has a weakly larger right-hand side. The initial unit counts satisfy the inequality.

Here is the checked proof of `TopTwo.challenger_balance`. The statement introduces the finite arm type, decidable equality, natural-valued counts, the two labels, their distinctness and the failed balance inequality, in that order. `single_le_sum` bounds the challenger's square by the sum over all arms except the leader, and `nlinarith` uses the comparison of squares. [Lean source](lean/Solution.lean)

```lean
theorem challenger_balance : challenger_balance_stmt := by
  intro β _ _ n b c h hb
  have h1 := single_le_sum (s := univ.erase b) (f := fun i => (n i)^2)
    (fun i _ => Nat.zero_le _) (mem_erase.mpr ⟨h,mem_univ c⟩)
  have h2 := h1.trans (le_of_not_gt hb)
  nlinarith
```

**2. Compare the chosen score with each alternative.** The empirical gap is at least $d/2$ and $1/N_B+1/s\le2/s$. The logarithmic term is nonnegative, so the score is at least $sd^2/16$. The score for any $j\ne B$ is at most $D^2N_j/2+\lambda\log N_j\le (D^2/2+\lambda)N_j$. Since $C$ minimizes the score,
$
N_j\ge \frac{sd^2}{16(D^2/2+\lambda)}
\quad\text{for every }j\ne B.
$
The leader already has $s$ samples or more. A challenger pull at a linear count can therefore certify a linear floor for all arms. Establishing that such a pull occurs is the preceding step in the exploration proof. [Manuscript §2](manuscript.md#2-what-the-balance-rule-forces)

**3. Start immediately after the final violation.** The answer is $K+t+2$. With zero violations it is $K+1$. Infinitely many violations give $N_0=\infty$. Lean forms the supremum of stamps that equal $K+t+2$ at a violation and $K+1$ otherwise. The equivalence in `first_permanent_iff` places this supremum at or below $K+n+1$ exactly when all local times $t\ge n$ are good. [Lean source](lean/Solution.lean) · [Verification scope](review/scope.md)
