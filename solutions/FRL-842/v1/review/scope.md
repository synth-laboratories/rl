# What is proved and what is checked

The model is the finite discounted, unregularized case of [Fluri et al.](https://arxiv.org/pdf/2406.15753v3#page=5). The center of the absolute-error ball is the true state-action reward. Real proxies may take arbitrary values, and ties count against safety. The upper bounds use binary rational input and a positive range of true returns. The membership and search questions have distinct answers even when only one training distribution is supplied.

## Mathematical scope

The [manuscript](../manuscript.md) bounds direct lists above and below, gives an exact minimum universal list by LP pruning, classifies safety and witnessed search, and gives a polynomial-query hardness proof for bare affine separation on a restricted slice. The decision hardness allows fixed constants and deterministic transitions. The gap example has uniform normalized training occupancy. The approximation lower bound for simultaneous LP and SDP systems uses the external stable-set theorem identified in Section 9. There is no sharp general exponential base, claim of polynomial delay, or result on entropy-regularized optimization.

## Formal scope

The [Lean development](../lean/Solution.lean) has 47 declarations with explicit type comparisons and [axiom reports](verification.json). A second compiler invocation reproduced the same record. The checks cover the following components.

* Coordinatewise Bellman repair, minimal weighted cost, occupancy comparisons and minimization over a tied face given feasible witnesses.
* The midpoint counting obstruction, its full binary family and the equivalence to the real-valued two-action proxy test on scaled masses.
* The exact reduction from a finite weighted problem with unrestricted edge routing and vertex optimality constraints to covering edge mass. It proves both directions and the finite completion bound for missed edges.
* Attaching leaves, complementation, the independent-set inequality and the margin and occupancy arithmetic, including the uniform cubic case.
* A coordinate extraction argument for a tight row and the maximum-coefficient argument for affine separation at fixed tolerance, under the stated inequalities.

The written proof supplies the discounted MDP interpretation and required existence results, the arrangement and large-alphabet counts, the complete graph and formula reductions, complexity classes, lift duality and the external lower bounds. The formal file does not implement a complexity-theory reduction, a solver, or verification of the cited papers. The check record lists the precise statements and dependencies. Human review is pending.
