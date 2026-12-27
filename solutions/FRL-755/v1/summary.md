# FRL-755 · Can majority, unanimity and pooling always agree?

**No.** No single rule on every linear ranking domain can have all three properties below.

* It preserves every unanimous comparison.
* Whenever the strict pairwise majorities form a feasible ranking, it selects that ranking.
* If two batches produce the same complete ranking, pooling them produces it again.

The question matters even when every voter and the collective decision can use the same features and the votes are perfectly observed. The obstruction already appears with 146 alternatives and 42 real coordinates. Every list used in the argument has at most 273 votes.

The construction encodes a six-by-six array in a ranking. A feasible array always has at least one complete positive row. Carefully chosen votes let the proof increase one row's majority margins while leaving all other margins unchanged. Two ways to group a single ordered list then force different outputs. Even a rule allowed to depend on the order of the votes faces the contradiction.

**Yes** for the weaker first-place guarantee. Choose the winner by first-place count. Among ballots with that winner first, choose the most frequent full ranking. Fix both tie orders in advance. This rule takes polynomial time, respects unanimity, preserves strict first-place majorities and survives pooling.

[Construction](manuscript.md) · [Exercise](exercise.md) · [Formal scope](review/scope.md) · [Earlier results](review/literature.md)

Human technical review is pending. Priority is unestablished.
