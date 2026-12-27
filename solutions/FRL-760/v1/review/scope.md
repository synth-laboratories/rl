# Scope of the proxy guarantee

The [question](../../../../questions/FRL-760/v1/question.json) combines two specifications. The [paper](../manuscript.md) keeps the policy spaces and the meanings of safety separate.

**Pairwise comparisons.** A strict proxy improvement must never lose more true value than the tolerance. A tie is allowed to hide a large loss. The test uses the actual occupancy differences in their linear span. No dimension or density of the parameter domain is required for this test. The analytic consequence assumes connectedness, openness and nonconstant returns. The positive-tolerance existence result assumes compactness and at least two independent directions of occupancy change.

**Safe planning.** The decision ranges over the entire discounted occupancy polytope. The adversary chooses a single projected reward against which both the learner and the best alternative are evaluated. Its length equals the projected proxy length. The same hidden reward must also make the learner at least as good as the reference, for every choice in the cap. The calculation specifies the projection space because retaining unreachable coordinates can change the answer. Fixed-reference Pearson correlation, arbitrary reward scale and new reward observations during deployment change the problem.

## What Lean checks

The [32 statements](verification.json) in the [formalization](../lean/Solution.lean) include the geometric equivalence using the double polar, analytic order rigidity, a compact-family construction given an independent vector, the support formula, the safe-move test and the conic feasibility equivalence for a set of alternatives dominating all linear maxima. They include the endpoint and line cases.

The MDP interpretation, the identification of the double polar with the closed generated cone, reduction to a finite set of vertices, minimax certificates, threshold interpretation and examples are supplied in the paper. No claim of a polynomial-size vertex enumeration is needed.

Human technical review is pending.
