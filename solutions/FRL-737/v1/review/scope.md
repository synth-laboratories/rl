# Scope of the policy-library bounds

The [question](../../../../questions/FRL-737/v1/question.json) asks for worst-task performance. The proof uses tasks on the positive weight simplex, a Euclidean norm bound on transition features and finite discounted dynamics. Library members are stationary Markov policies fixed before the task is given. They may randomize. GPI uses their exact action values with the original task weights, with no second planning sweep or memory of a preceding branch.

The dimension bounds take the worst case over arbitrary finite state and action counts. The fixed-dimension constants may depend on dimension. The growing-dimension estimate is for the logarithm of the required size. The exact compression identity concerns a supremum over instances. A worst instance for one quantity need not be worst for another.

The hardness results use explicit rational data with varying feature dimension. The verification classification uses a rational library and fixed lexicographic ties. Deterministic singleton selection is complete for the second existential level of the polynomial hierarchy. Arbitrary randomized singletons inherit hardness. The exact upper complexity for arbitrary real action probabilities remains unsettled. Verification at threshold zero requires actual attainment, as [§8](../manuscript.md) illustrates.

## What Lean checks

The [39 statements](verification.json) in the [formalization](../lean/Solution.lean) check comparison and transfer inequalities, support approximation, incompatibility of merged continuations, the coloring obstruction and gap, estimates forcing sign consistency and quantified clause losses, and two nonattainment mechanisms.

The [paper](../manuscript.md) supplies the MDP realizations, packing counts, reductions, computational membership arguments and the interpretation of the algebra as discounted policy values. The file does not encode complexity classes or the full asymptotic argument. The coverage here concerns the library needed for exact evaluation. Estimating that library from experience raises separate statistical questions.

Human technical review is pending.
