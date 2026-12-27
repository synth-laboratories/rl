# FRL-761 · How many rewards does a task need?

Two problems that sound similar can have opposite answers. A designer may want a reward that accepts exactly the right set of policies. Or the designer may only care that every policy an optimizer returns does well on the true objective.

**Exact selection.** Take a list of policies in a known, finite discounted environment. To implement an acceptance rule with several rewards, one can demand that each score pass its own threshold or accept all policies that no other listed policy dominates. For either rule, testing whether two rewards suffice is NP-complete. The same holds at any fixed larger budget. Even specifying the entire order can leave this problem hard. The proof encodes the colors of a hypergraph as signs of reward differences on a deterministic two-action chain. The threshold case uses classical geometric hardness. [Paper §§1–4](manuscript.md)

**Scalar approximation.** Every scalar optimum set contains a vertex of the occupancy polytope. Conversely the designer can select any one vertex. Thus the best guaranteed utility is the best utility floor among these vertices, taking the worst policy with each occupancy. For stationary policies and trajectory-based utility at positive discount, the gap is the advantage of randomization over the best deterministic policy when the whole stationary class is available. [Paper §§5–6](manuscript.md)

For example, let two actions have objective vectors \((1,0)\) and \((0,1)\). If utility is the smaller coordinate, a fair coin scores \(1/2\). Every scalar reward admits a pure optimum scoring zero. With \(k\) objectives in \([0,1]\), the sharp worst gap is \(1-1/k\). The paper also gives separate risk bounds for finite menus and full policy classes. [Paper §7](manuscript.md)

[Formal scope](review/scope.md) · [Prior results](review/literature.md) · [Exercise](exercise.md)

Human technical review is pending. Priority is unestablished.
