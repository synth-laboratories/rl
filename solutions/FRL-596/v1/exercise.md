# Exercise · Why an excursion must end

Choose an anchor in one live block. Stop at the anchor or on leaving the block. A sure self-loop is possible at one state under one joint action, even though another joint action would take play to the anchor.

1. Why does reachability in the graph of possible transitions fail to bound this return time?
2. Remove the sure-stay options more generally by assuming no nonempty proper trap. Explain a finite test certifying that an excursion ends with positive probability within the block size, uniformly over action choices.
3. How does one obtain a geometric tail under history-dependent play?

## Answer key

**1.** The players can choose the sure self-loop at every visit. The possible-transition graph can be strongly connected while this play stays at one ordinary state forever.

**2.** Start with the live states other than the anchor and successively delete any state where every joint action has a positive chance of leaving the remaining set. A nonempty stable remainder would be a nonempty proper trap. Within at most the block size the remainder is empty. For each state, its deletion step gives a rank that can decrease with probability at least the smallest positive transition probability, or stop the excursion. The Lean theorem `return_criterion` verifies the equivalence between no proper trap and strict bounded-step survival for every anchor. [Lean source](lean/Solution.lean)

**3.** Conditional on surviving one block of steps, the same bound holds for the remaining history, since it holds for every state and permitted action choice. Multiplying the survival bounds gives a geometric tail. This is the role of the checked `geometric_clock` and the manuscript's stopping-time estimate. [Lean source](lean/Solution.lean) · [Manuscript](manuscript.md)

The checked equivalence uses the stopped table for the forward direction. For the reverse direction, an anchor outside a proposed proper trap leaves the same trap intact after stopping, contradicting strict finite-step survival.

```lean
theorem return_criterion : return_criterion_stmt := by
  intro S A _ _ _ P
  refine ⟨fun h o => strict_block _ (stop_transient P o h), ?_⟩
  intro hc U hu hne
  obtain ⟨s, hs⟩ := hu
  obtain ⟨o, ho⟩ : ∃ o : S, o ∉ U := by
    by_contra! h
    exact hne (eq_univ_of_forall h)
  by_contra hn
  have hk : ¬Leaks (stopped P o) U := by
    rintro ⟨i, hi, ha⟩
    apply hn
    refine ⟨i, hi, fun a => ?_⟩
    refine lt_of_eq_of_lt (sum_congr rfl (fun t ht => ?_)) (ha a)
    have ht' : t ≠ o := by rintro rfl; contradiction
    simp [stopped, ht']
  exact (ne_of_lt (hc o s)) (survives_inside _ _ hk _ s hs)
```
