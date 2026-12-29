# Formal scope of the reactive planning result

The question asks for an algorithm competing with the best memoryless stochastic policy under discounted reward. We use explicit rational data and draw a fresh action at each visit. The negative result is by computational hardness. The unconditional lower bound on the length of an ordinary fraction is for a different objective, the starting-law average with multiple recurrent classes.

## Conflicting tests and discount

The formal comparison in the public record is against `Reactive.discounted_gap_stmt`. The namespace throughout is `Reactive`. For any finite 3-CNF formula, $k$ copies, length $H$, discount $\gamma>0$ and target fraction $4^{-k}<c\le1$, satisfiability is equivalent to admitting test probabilities and a law of private plans reaching at least $c\gamma^H$. The comparator here is the yes-case value. The normalized return used in the comparison is the reward from a successful path that reaches a paying sink after $H$ transitions.

* `Place` lists selectors, test states, padding and sinks. `observation_bound`, `actual_clash` and `private_tree` check the ambiguity cap, the shared signal on two distinct required states of an unsatisfied assignment, and the binary choice of a literal.
* `regroup`, `conflict` and `perfect_run` prove the product formula, the $1/4$ bound and the deterministic witness for a single check. The path probability is defined by independent test factors. `amplification` and `deterministic_witness` allow a joint law for all private selections. This enlarges the no-case class. A point mass and zero-one probabilities attain the yes-case score.
* `discounted_limit` proves the geometric sum limit for a paying sink. `mixing_horizon`, `minorization` and `mixing_gap` verify the choice of time scale, the common lower bound on the reset rows and the separation under a score perturbation. `pairing`, `reset_stationary`, `reset_discounted`, `stationary_error` and `discounted_error` derive the reward identities and bounds given finite balance and value equations. The hypotheses include the indicated laws and, for the error bounds, unit-range values.

The paper builds and sizes the full state-transition table, explains how the random choices induce the product and selector law, proves the common successful length and applies the balance identities to that table. The finite-chain existence, uniqueness and mixing claims, choice of rational thresholds and reduction from SAT are also on paper.

## Average reward from a specified start

For $d=t+1$ pairs, the probability list gives both occurrences of each signal the same probability. `good`, `bad` and `back` describe the three outcomes of an attempt. `within` uses the transition clock. A first miss restarts after one transition, a hit followed by a miss advances after two and a double hit fails. The empty suffix has succeeded. `actualMean` averages the probability of already being in success.

* `exits`, `renewal`, `gain_interior` and `odds_test` handle the exit probabilities and gain, including policies with zero success. `geometric_time`, `uniform_error` and `restart_average` connect the recursion to the limit of the expected average, including the case of endless restarts.
* `complete_square`, `tail_bound` and `tail_equality` solve the suffix optimization and construct attaining tails. `exact_threshold`, `endpoint_attained`, `threshold_recursion` and `limiting_threshold` characterize the first probability at a prescribed relative error. The final result quantifies over genuine suffix lists and the limit of the time averages.
* `no_maximum`, `forced_size`, `denominator_floor` and `dyadic_floor` give nonattainment and necessary denominator sizes. `double_argument` and `quadratic_iteration` check the closed form in the parameter $u$, and `fraction_step` checks one rational update and its size. The bit-count interpretation, choice of the square-root parameter and the translation between the list and the explicit POMDP are in §4.

## Upper bounds and succinct policies

| Paper step | Checked components and hypotheses |
| --- | --- |
| §3, rounding a row | `grid_size`, `grid_policy` and `row_error` perform upward rounding with an integer grid, then normalize. The checks cover the denominator, the pointwise lower bound and the row error in the sum of absolute differences. |
| §5.2, excess of a tree | `cost_decomposition`, `cap_cost`, `price_transfer` use nonnegative integral slacks and cut charges. Given a comparison selection and a reference selection crossing every cut, with tight slacks and single exits for positive charges at the reference, they show both minimality comparisons and preservation of every capped excess. |
| §5.2, ray coefficients | `small_point` takes a nonnegative decomposition into bounded integral rays and an integral point at height one. It constructs a bounded integral point at height one by removing integer multiples of height-zero generators. |
| §5.3, numerical errors | `change_bound`, `change_relative`, `stable_ratio` and `retention` control a scaled sum under a cap-preserving change, the relative ratio and the product of the stated retention factors. They take the unit coefficients, cap conditions, size estimates or relative bounds in their respective statements as hypotheses. |
| §6, elimination | `elimination_equivalence`, `delete_loops` and `reset_persists` verify the flow equations in both directions for one deletion with positive exit sum, cancellation of self-loops and persistence of a positive edge to the retained base. |

The full tree theorem, leading reset expansion, contraction proof producing the cut family, elimination of shared exponent variables and minor bounds producing the ray representation remain paper arguments. So do the effects of row rounding on the unichain tree sums and the policy search in §3, the complete bit bounds, normalization, repeated elimination, leading orders, finite-precision analysis and the deterministic and randomized complexity implications. No claim is made that Lean proves a complexity-class separation or certifies the full algorithms.

Every checked theorem has a public statement comparison and an axiom report. Human technical review and priority remain pending.
