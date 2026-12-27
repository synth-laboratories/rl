# Exercise · Lower bounds from an unchanged transcript

A deterministic learner chooses occurrences and predictions from its observable history. On the all-zero target let $T$ be the set of points it tastes. Suppose an admissible target $R$ has positive labels only at points outside $T$.

1. Prove that switching to $R$ preserves every observable step of the all-zero play.
2. Suppose that every possible set of fewer than $b$ tasted sites misses an admissible target with at least $b$ positive occurrences. Prove that this learner makes at least $b$ mistakes on some fixed target.
3. Why can the same comparison still be used with a randomized learner?

## Answer key

**1.** Induct from the empty history. The next occurrence and prediction agree because the observed histories agree. Every tasted point still has label zero under $R$. Untasted labels remain concealed. Thus the observable histories continue to agree.

**2.** If the all-zero play already pays $b$ mistakes, choose zero. Otherwise fewer than $b$ distinct sites were tasted. Choose a missed target with at least $b$ positive occurrences. By part 1 those occurrences remain untasted and predicted zero, so the learner misses all of them. The checked argument applies this reasoning to the strategy's actual path. [Lean source](lean/Solution.lean)

```lean
theorem null_obstruction : null_obstruction_stmt := by
  intro X s n b F hf h
  by_cases hc : b ≤ cost ∅ (path s ∅ n [])
  · exact ⟨∅,hf,hc⟩
  obtain ⟨R, hr, hd, hm⟩ := h _ (lt_of_le_of_lt (null_charge _) (lt_of_not_ge hc))
  refine ⟨R,hr,?_⟩
  rw [same_path s R n [] hd]
  exact hm.trans (unseen_charge R _ hd)
```

**3.** Condition on the random tape and apply the deterministic comparison under a target distribution chosen independently of that tape. A uniform lower estimate on coverage failure for each tape gives the same lower estimate after averaging. At least one fixed target then has the averaged mistake probability. [Manuscript](manuscript.md)
