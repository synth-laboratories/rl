# What the submission covers

The [main result](../manuscript.md) treats finite discounted graphs with at least one action per state, independent choice of each transition row, and \(0<\gamma<1\). An allowed edge may receive probability zero. The same addition must preserve every optimal-policy tie for every compatible kernel, starting law and base reward. The policies act on the same state-action histories. The reward is a payoff, with no change to the information available for control.

## Machine-checked argument

[Lean](../lean/Solution.lean) checked 44 named statements, with [type and axiom reports](verification.json). A second compilation reproduced the verification record.

* **exactDecomposition** and **graphCriterion** give the finite row argument abstractly, assuming each deterministic choice has trivial joint kernel. They use single-row changes and induction.
* **discountedUniqueness**, **deterministicSuffices** and **invarianceGraph** supply the discounted setting, the passage to stochastic rows, and the criterion in expected Bellman equations.
* **shiftIff**, **fullShift** and **optimalityCharacterization** work with nonnegative discounted occupancy functionals. The code constructs each selected policy’s value operator using finite-dimensional invertibility and proves positivity.
* **payoffSummable**, **discountedFlow**, **playsAreLegal** and **pureValue** handle infinite discounted sums and the deterministic policies needed to pin down every row.
* **equivalentTests**, **universalSpace** and **policyGraph** connect the stream of state-action laws, the optimizing sets and the graph criterion. The stream formulation quantifies over arbitrary compatible marginals. All successor distributions, starting probabilities and base edge rewards are quantified in the definitions.

## Written arguments

Section 9 explains the passage between policy histories and marginal laws. The code does not develop a probability space of infinite histories. The dimension count and polynomial graph algorithms are written proofs. The new design, scheduling, inverse-learning and stability results in §§4–8 are also written proofs. The experiment count measures different kernels under full observation of the stated tables. It does not give a bound on sampled trajectories, a single-start partial table or unknown-temperature identification. The simultaneous design uses a common discount across probes.

The stability result controls the edgewise sup distance by the spread of ordinary expected returns measured in the specified experiments. A list of minimum exact size can be poorly conditioned. The constructed list attains the worst-case count and the minimum count with a single additional action. Optimal conditioning under the minimum count on general individual graphs is left unresolved here.

Human technical review is pending.
