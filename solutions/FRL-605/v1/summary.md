# How many portfolio returns must be kept separately?

Suppose two assets have a return of $(1,0)$. With equal holdings the wealth multiplier is $1/2$. A competing portfolio concentrated in the first asset earns twice as much. Replacing equal holdings by $(\epsilon,1-\epsilon)$ makes this ratio $1/\epsilon$. Guarantees that require bounded gradients miss this part of the question.

**With logarithms and exponentials as exact operations, the broad existence question already has a positive answer.** [Jouanne, Santoni and Scullin](https://arxiv.org/pdf/2612.38058#page=2) obtain regret $O(d\log(T+d))$ with work independent of the horizon. Their faster variants keep $O(d^2)$ individual rounds. They [ask whether a linear count suffices](https://arxiv.org/pdf/2612.38058#page=64).

## A group can have many directions

The proposed algorithm turns every return into a quadratic. It combines groups by adding matrices and coefficients. Subsequent operations affect a whole group. At most $8\cdot2^{60}d+1$ groups are present at once, counting every singleton. A combined matrix can have full rank. **Total memory remains $O(d^3)$ real numbers.**

The challenge is what to do when a group becomes inaccurate. Discounting an entire matrix inside a determinant can cost an amount proportional to its rank. Give the group a separate log weight and make reducing that weight cost a small fixed amount per unit. At the optimum, the group's contribution to the derivative is capped. A single discount then has a fixed price regardless of rank.

If many groups need attention at once, the algorithm updates all their losses at the current portfolio and then adjusts their determinant contributions one at a time. The proof shows why a group cannot keep requesting changes within one round. Over time the accumulated slack between the true losses and the final tangent lines pays for all the discounts.

## What has to be computed?

The faster version in §9 uses $O(d^5\log^2(2d))$ real field operations and comparisons per round. It stores positive multipliers. It approximates a change in a log weight by repeated squaring, with an error that decreases quadratically as the change tends to zero. This matters because an uninformative observation can leave almost no room for numerical error.

These are theoretical bounds with very large constants. Exact arithmetic leaves the cost of representing the numbers unresolved. The [scope review](review/scope.md) identifies which parts Lean checked. Human review is pending.
