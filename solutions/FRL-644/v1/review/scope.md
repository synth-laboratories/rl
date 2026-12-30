# Formal scope

The target is the comparison of path distributions in §2, with additional checks on visits and the geometry of the decision rule. A finite tree branches according to two laws at each internal node. Incoming masses can be zero. Two nonnegative local charges must sum to at least the squared Hellinger distance at that node.

`BlindImitation.two_costs` bounds the terminal squared Hellinger divergence by 14 times the sum of the separately capped costs. The formal proof carries a reserve for earlier charges down the tree. `reverse_costs` bounds either full local cost in the other direction. `return_bound` compares the expected value of any fixed terminal reward in the unit interval. The exercise gives a two-step example. Its rare branch has disjoint outcomes and exceeds the cap.

`leave_one_out` checks a deterministic inequality underlying the repeated-visit argument. The separate tests of action ratios, a central cut, strict separation under scalar confidence bounds, and a unit-ball cap do not check the entire algorithm.

Statistical concentration, the sampling and update schedule, the working precision of the optimizer, the full upper and lower sample bounds, and the fitted Q replay procedure require the manuscript. Human review and priority remain pending.
