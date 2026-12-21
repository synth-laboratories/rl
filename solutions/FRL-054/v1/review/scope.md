# What the formal proof covers

**Yes.** The reduction in [FRL-054, revision 1](../../../../questions/FRL-054/v1/) works for a two-step preview of a three-decision process. The formal artifact checks the equivalence for a concrete family of games. The [manuscript](../manuscript.md) supplies the interpretation as a tabular process, the polynomial encoding and the appeal to Feedback Arc Set.

## What is visible when

[Lines 15–66](../lean/Solution.lean#L15-L66) specify a graph, its acyclicity test, the two kinds of root outcome and all remaining actions. A vertex stands for a coin state. The extra final state is the safe option. The first reward is always zero. At the root, the best score available under a given first move is the middle reward plus the larger of the two reachable scores. Both plans are feasible deterministic time-dependent policies in [Merlis’s Eq. 37](https://arxiv.org/pdf/2601.10418v2#page=40). For a realized deterministic preview, any path's specified actions can be extended arbitrarily off the path.

The formal first action can depend on the sampled arc and context, never on the unseen bit. On a check the arc tail can be hidden. Allowing different tie choices on indistinguishable checks enlarges the class covered by the upper bound. The constructed table strictly wins every check. A fixed lexicographic plan rule is therefore covered. Choices on impossible observations may always be extended by a maximizing action.

[Lines 68–108](../lean/Solution.lean#L68-L108) recompute the best remaining path for each bit. This is exact because the second decision sees the rest of the episode and the two last actions agree. The result averages the two payoffs, then averages over the two observations per arc. This calculation would fail if the bit could be inferred at time one, or if the second action were fixed at time one. Each graph has a nonempty arc set. The source problem's empty case is handled separately.

## Four checked statements

- [Feasible rule](../lean/Solution.lean#L187-L199). A selector choosing the first action in a tie always maximizes the visible objective. This rules out a vacuous universal quantifier over selectors.
- [Extraction](../lean/Solution.lean#L291-L297). Every real table gives an acyclic subset and an upper bound on value. [The local inequality](../lean/Solution.lean#L201-L241) includes the comparison bonus, a check that can tie, and a safe score of arbitrary size.
- [Synthesis](../lean/Solution.lean#L298-L304). Every acyclic subset gives one bounded table that works for all admissible tie choices. The [rank argument](../lean/Solution.lean#L130-L178) uses nonempty directed paths and proves the separation needed for strict preference. The table entries are ratios of integers by construction.
- [Decision equivalence](../lean/Solution.lean#L305-L321). For every maximizing rule, the threshold is attainable exactly when the graph has an acyclic subset of the requested size. The [closing checks](../lean/Solution.lean#L326-L333) compare the declarations with the target types and print their axiom dependencies.

## Review limits

Lean verifies the combined source file. It does not formalize a general-purpose MDP interpreter, the bit complexity of writing the instance, the classification of Feedback Arc Set or the corollary for approximating the optimal value. A separate AI reader checked model correspondence, including time independence, the fallback payoff, ties and the size of the explicit outcome list. The searches and proof came from the same project. No human technical review or priority determination is recorded.
