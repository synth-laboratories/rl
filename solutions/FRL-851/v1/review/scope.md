# What this submission establishes

## The question

[Lee, Gil and Kang, §6](https://arxiv.org/pdf/2612.38141v1#page=17) ask about constant-factor agnostic approximation from sampled labels. The answer here assumes a finite known policy class, a common environment with fresh episodes, and conditionally independent auxiliary labels at visited histories. The learner chooses its own actions. A label has no effect on the state sequence. The target is squared Hellinger distance between joint state-action trajectory laws.

[Sections 1–3](../manuscript.md) suffice for the clean upper bound. The estimation term is of order \(\log(M/\delta)/n\) with a universal approximation factor, simultaneously in the number of episodes. The output is a single candidate. The policy generating a particular training episode may depend on earlier data. Evaluation uses no expert feedback. The mathematical result allows countable alphabets with exact probability operations and sums. It does not bound the cost of those operations or claim practical constants.

## Extensions

The noisy results assume the stated known channel. In the theorem uniform over horizons, domination controls replacement mass on each positive teacher-candidate coordinate. The lower bound can choose the context count and episode length. The fixed-horizon result distinguishes a realizable statistical term from the approximation factor at a given statistical price. It does not claim a complete pointwise minimax formula for every fixed horizon, error budget and sample size. Unknown channel estimation and labels that influence the rollout require separate arguments.

## Formal checks

[Lean](../lean/Solution.lean) checks 54 named statements with [type comparisons and axiom reports](verification.json), reproduced by a second invocation. These include the backward selection probabilities, local overlap and transfer inequalities, finite product and score calculations, cancellation in weighted comparisons, reciprocal and exponential bounds, and the finite selection and error inequalities.

The statement named `cleanEstimate` combines explicit numeric certificates into the clean oracle inequality. The manuscript proves how those certificates arise under the proposed learner. It also supplies the probability-space construction, countable summations, time-uniform argument, noisy analyses and statistical lower bounds. These steps have not all been formalized. Human review is pending.
