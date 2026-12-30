# Which guarantees does the submission address?

The question leaves the regret comparator unspecified. We use expected costs for controllers acting before the next innovation. In the bilinear problem the comparator knows the plant. In the switching problem the comparator may use the current mode. The scalar Riccati recursion is independent of the mode, so telling the comparator all future signs gives the same optimum. The learner has full state observations and no mode label.

## A stopped tree of commands

The main formal target `HiddenModes.amplify` is a finite probability version of (17). The root can have a random state $x$. A bounded variable $z$ can be correlated with that state. The only centering condition used on later disturbances is zero weighted product with $z$ at each node. A command can use the entire past path and random seed. In previous-sign coordinates the two child states use that same command with opposite signs. Thus the theorem allows strictly more information about past signs than the learner receives.

Lean proves the cancellation, constructs a single path **after averaging**, and bounds its expected state energy. Its depth and number of flips satisfy the given budgets. The proof first uses the exact stopped mass. The residual mass profile has value one at every stopped leaf and can be realized by commands at interior nodes. The bound using the sum of two geometric terms is a relaxation. At multiplier two, the fair two-point example starts from one, permits arbitrary commands and uses the same mean-zero disturbance at all nodes. It forces expected energy at least $9^s/4$ at some depth at most $2s$ with at most $s$ flips. Independence of these example disturbances is unnecessary.

`forced_tracking` connects a reached state to accumulated squared tracking errors in a finite experiment starting at one. The noise second moments are at most one and the closed-loop multiplier has magnitude at most one half. The separate scalar Riccati calculation checks a suitable gain. No assumption of high tracking error is imposed. The stationary cost identity, the state-one start of this illustration and the zero start in the Gaussian paper must be distinguished.

## Other checked steps

* At multiplier one the algebra checks the sign mixture, equality of the conditional means given the scalar probability of a correct report, the range of the virtual state and a bound on the number of matching reports within a phase. The Gaussian probabilities and martingale estimates are manuscript arguments.
* At an unstable multiplier, the change of variable in Section 9 is checked on both high-state branches without the new disturbance, including the damping and dissipation inequalities. The separate noise process and counting argument are outside the formalization.
* For (4) Lean completes the square in the second command, gives the unique optimizer, and proves the expansion with a signed remainder and its bound. The sign interaction is summed on a finite graph. `graph_rounding` combines an assumed quadratic growth estimate, variation of the interaction and a comparison cost. `cut_extraction` turns small aggregate gaps satisfying a per-command inequality into a good cut in a finite list. These statements do not assume the existence of a good command in the list. For instance, one edge with opposite endpoint signs achieves the reduction in the interaction, and the gap inequality can be used with exact gaps and zero error.

## Limits

The Gaussian integrals and scalar wells, bounded-degree estimates, hard graph promise, bit simulation, expected online reduction, Gaussian change of measure and full minimax conclusions are in the manuscript. The submitted complexity result is conditional on the computational model. The switching lower bounds already use two possible signs and do not require uncertainty about the dictionary. Matching upper bounds for general unknown matrices, a learner who sees modes before acting, or competition only with a single fixed policy are outside the claims. Priority is unestablished and human review is pending.
