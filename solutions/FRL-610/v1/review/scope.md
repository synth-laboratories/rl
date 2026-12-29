# Scope of the two-action certificate

The featured statement is `Guess.two_actions_stmt`. It addresses Proposition 7 in §9 of the [paper](../manuscript.md). The formalization uses all models in that example, including both auxiliary models. There is no finite bound on the horizon or number of candidate coordinates built into the proof.

## Experiment and decisions

* `data_law` proves that the real weights of each full observation sum to one and are nonnegative. Every decision sees the same signal experiment. Both games pay a deterministic function of that signal and the action. `binary_pay`, `payment_mean` and `same_rows` check the binary payments, their means and the involution exchanging the reward rows.
* A randomized action is represented by its mean sign $b$ in $[-1,1]$. It assigns probability $(1+b)/2$ to the positive guess. The expression for regret follows in prose by averaging the two payment means. An arbitrary rule in Lean is a bounded mean for every finite prefix of raw signals. The paper explains how to average out private randomness, past actions and the redundant rewards to obtain such a rule. That policy reduction is in prose.
* `Regime` requires a positive amplitude $a$ at most $1/128$, $4Ta^2\le1/16$ and $m\ge32(5/4)^T$. The model count uses a positive integer $m$. For every $T\ge1$, `example_regime` verifies the explicit choice $m=32\cdot2^T$ and $a=1/(128\sqrt T)$.

## The common curve

The radius argument $r$ in `curve` is **squared**. The distance `H2` sums squared differences of square roots. For every $r\ge0$ the upper and lower statements meet at the same value. The value is zero below $(2-\sqrt2)/64$ and $a$ from that point on.

* `Upper` quantifies over every reference mixture of the models. It gives one mean guess obeying the regret bound against the reference and every eligible original model. `Lower` exhibits a reference for which every mean guess faces an eligible original model with at least the stated regret. They imply the two global minimax formulas with and without the extra contender. These quantified bounds are the formal representation of the coefficient.
* `strict_majority` handles the low-radius case using an observed coordinate or tag for main models. For auxiliary models `aux_identity` gives an exact distance decomposition with a nonnegative remainder. `both_eligible` proves equality for both auxiliary models at the same reference. A point mass gives the lower bound even at radius zero. `exact_curve` assembles the bounds.

## Learning over time

`easy_total` gives a valid rule with expected regret at most $64a$ on every model. `mixture_power` averages densities **after** multiplying along a history with one hidden coordinate kept fixed. `mean_close` controls the expectation of each next decision. `hard_total` finds one fixed model on which a given valid rule incurs expected regret at least $aT/2$. In particular the ratio in this example is at least $T/128$ for positive horizons, using positivity of the one-round minimax cost as explained in the paper.

The proof does not assume bounded likelihood ratios in this example. The richer finite and interval constructions, online estimation bounds, sharp ratio theorem with bounded likelihood ratios, random-horizon comparisons, convex order, and one-step approximation in §§1–8 are manuscript results. No general efficient algorithm is claimed. Priority is unestablished and human review is pending.
