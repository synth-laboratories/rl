# What the vote certificate checks

**The source conjecture.** In `FrontierRL.NoisyVotes`, `success` is the probability of a strictly positive sum under the three-point score law. The function `labels` applies majority voting to an accuracy. The theorem `dorner_hardt` substitutes the two probabilities of exclusive correctness, the two ordered accuracies, any positive number of grouped items and any odd block size above one. It proves the strict inequality including the one-item and perfect-accuracy cases. The two sides use the same total label budget.

**The extension.** The theorem `one_label_wins` uses disagreement at most $4/5$. The theorem `sharpness` gives reversal at some common accuracy strictly between half and one for every disagreement strictly between $4/5$ and one. The declaration `always_active` checks equality for the endpoint example at one. The theorem `nested_majorities` treats fixed nonempty lists of odd arities at least three, on disjoint sets of draws. Arity one can be deleted.

**How to compare the arguments.** The manuscript proves the tie inequalities by a sign change in a density. Lean uses the same cosine moments with a recurrence (`moment_rec`), polynomial identities for small indices and induction (`moment_tail`). For nesting, the formal argument applies the single-level inequality successively. The proof below the theorem level therefore differs in places. The written derivation identifies the trial law with the sampling procedure and interprets the conjecture. Neither argument treats adaptive stopping or variation of correctness probabilities within a disagreement type.

[Lean source](../lean/Solution.lean) · [Verification record](verification.json) · [Proof](../manuscript.md)
