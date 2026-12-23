# What the proof establishes · FRL-571

No. For two unobserved reward contexts and the same known state dynamics, fixed coverage of every triple conditional on each context allows a constant gap for the target and an exponentially small difference for the logger. Every action has probability at least one quarter under both policies. The result concerns one history-dependent logging rule with no interventions. It is compatible with identification from an unlimited log.

## Checked argument

The [formal experiment](../lean/Solution.lean) takes $b=t+1$ and $L=2t+1$. It constructs product weights for binary words. It proves a coverage bound for a statistic depending on at most half the early coordinates when the logger agrees on balanced strings. It proves cancellation of equal context weights, the counter tail bound and the target query probability. The declaration no_polynomial compares the target event to every admissible test of the auxiliary log for all sufficiently large $t$ after the constants are fixed. The declarations product_test and testing_cost handle repeated independent episodes. The midpoint declaration checks the reduction from value estimation. The [verification record](verification.json) lists all exact targets.

## Written argument

The proof constructs the states and policies. For each selected tuple it permutes the early coordinates so that the selected early bits and the first reward fit in one block. It integrates out independent randomness and checks agreement on balanced strings. This supplies the test functions used by the formal coverage lemma. For complete logs, the common random transformation described at the end of the paper supplies the admissible test even on a last counter action entering the terminal query state. Taking the supremum over events and passing from the value estimator to the product test are written steps.

The exact optimal error curve for the known pair, including the coefficient calculation, finite sample thresholds and large-horizon asymptotic, is a separate written refinement. The formal exponential lower bound suffices to answer the question.
