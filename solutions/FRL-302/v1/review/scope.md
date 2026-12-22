# What the Lean proof checks

The statement covers [FRL-302, revision 1](../../../../questions/FRL-302/v1/) with finite hidden and observation spaces, any stochastic transition and emission matrices, every positive block length and every initial belief. Zero entries are allowed. The source proves the characterization both for general finite channels with an observation map and for the block law of the specified hidden Markov model.

## From the model to the test

- [The two second moments and the limit](../lean/Solution.lean#L33-L102). A test is centered separately on each word, including words of probability zero where the equation is vacuous. Inserting zero into the supremum gives ratio zero when no test has positive energy. The rate then takes value $+\infty$. The lower limit is relative to the entire simplex and permits a constant sequence.
- [The two possible obstructions](../lean/Solution.lean#L104-L161). An overlap means a common word **and** terminal state. A row can be covered by several disjoint alternatives. Each alternative must avoid the candidate row's whole outcome support. The alternatives can overlap one another and can also disappear in the limit.
- [The necessity argument](../lean/Solution.lean#L445-L720). A state with a word that no disjoint row can emit loses its normalized contribution as the defect tends to zero. The remaining alternatives lead to a kernel vector on the occupied rows or a witness outside them.
- [Components and the matrix](../lean/Solution.lean#L851-L981). Component labels are derived from reachability in the overlap graph of occupied rows. The formal predicate requires a nonzero vector in the kernel of the matrix of component word masses. By rank-nullity this is the rank inequality in Theorem 1.
- [The fixed-prior construction](../lean/Solution.lean#L731-L848) and [support enlargement](../lean/Solution.lean#L1424-L1469). In the first case the centered test works at the given belief. In the second case the proof constructs nearby priors and centered tests. The disappearing row can receive less mass than other rows that are themselves absent in the limit.
- [The actual path law](../lean/Solution.lean#L1799-L1930). An observation is drawn from the state before the transition. The recursive construction is stochastic and agrees with the sum of path weights. This step specializes the abstract finite channel to the model in the question.

## Scope of the conclusion

The [eight comparison targets](../lean/Solution.lean#L1935-L2016) cover the passage to normalized sequences, necessity, sufficiency, the finite-channel equivalence, the component formulation, the exact path law, the hidden Markov model equivalence and its canonical matrix form. A separate model reconstructed the source from thirteen fragments and replayed the comparisons with the pinned compiler. The reported axioms were propositional extensionality, classical choice and quotient soundness.

The [paper](../manuscript.md) also derives the fixed-prior rank criterion, a quantitative formula for the entire envelope, examples and finite algorithms. Those additional statements and complexity estimates are written arguments. A zero lower envelope at a belief need not imply a zero rate there, or a failure of asymptotic filter stability. The [prior-work review](literature.md) describes the connection to actual filter trajectories. The interpretation of the checked statements, written proofs and priority remain subject to human review.
