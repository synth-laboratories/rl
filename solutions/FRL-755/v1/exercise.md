# A rule that does survive pooling

A rule picks the most frequent first-place candidate and then the most frequent ranking among ballots with that candidate on top. Both steps use fixed priorities in ties.

1. Can this rule violate a unanimous comparison lower in the ranking?
2. If the same first-place candidate wins in two profiles, why does that candidate win after pooling?
3. Does this rule implement every feasible strict pairwise majority? Use three candidates and the ballots \(3\times ABC,\ 2\times BCA,\ 2\times CBA\), with earlier letters preferred. All rankings are feasible on the standard basis of \(\mathbb R^3\).

## Answer key

**1.** No. The rule returns a ranking from the submitted ballots. Every ballot honors each unanimous comparison.

**2.** For every opponent, the winner's count advantage is nonnegative in each profile and strictly positive if the opponent has higher tie priority. These properties survive addition. The same argument applies to the second stage when the two complete outputs agree.

**3.** No. Candidate \(A\) wins the first-place vote \(3\) to \(2\) to \(2\). The pairwise majorities prefer \(B\) to \(A\) by \(4\) to \(3\), \(C\) to \(A\) by \(4\) to \(3\), and \(B\) to \(C\) by \(5\) to \(2\). The required ranking would be \(BCA\). This shows a failure of one rule. The [general impossibility proof](manuscript.md) has to rule out every rule on its constructed domain.
