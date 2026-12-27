# What the voting obstruction covers

**No.** For the [pairwise question](../../../../questions/FRL-755/v1/question.json) the proof gives a single domain on which no resolute rule can meet the three axioms. Each input and the output must be a feasible strict ranking on the same finite feature list. The rule need not be anonymous. Majority means strict majorities on every pair, all simultaneously feasible. Pooling concerns equality of the complete selected rankings.

The construction refutes universal existence, including for polynomial-time rules. Its dimension and profile sizes are upper bounds for a witness. They need not be minimal. The proof leaves room for rules on special domains, stochastic outputs and procedures allowed to change features. The first-place variant has a positive answer on every such domain for explicit nonempty profiles.

## What Lean checks

The [formalization](../lean/Solution.lean) contains 59 named checks with [axiom reports](verification.json). It uses ordered lists of regular linear weights representing ballots. It checks block separation, sign realization, reversals, the effect of a pair of extra ballots, the forced-row lemma, the finite collision of two output rows, the final majorities, and the contradiction for every rule satisfying the formal axioms on the required sizes. The [paper](../manuscript.md) explains how a rule on rankings lifts to the formal model.

The positive checks establish the counting and pooling properties of the weaker rule, conditional selection from the observed ballots and the strict-majority guarantee. The implementation by sorting and the input-length bound are argued in prose. No inference is made about a particular trained reward model.

Human technical review is pending.
