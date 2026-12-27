# Research record · FRL-781

[Question, revision 1](../../../../questions/FRL-781/v1/) · [Proof](../manuscript.md) · [Verification](../review/verification.json) · [Stage record](research.json)

For fixed population projections the manuscript characterizes when every greedy backup respects a known outside option. It also gives algorithm-specific lower bounds and a discounted learner that attains the comparator transfer bound with inverse-square dependence on accuracy up to logarithms at fixed dimension, horizon and radius.

Lean checks the projected control equivalence, a randomized comparator bound, lower-bound calculations, pooled Bellman identities, adaptive matrix estimates, randomized critic moments, weighted policy updates, stopping and selection inequalities. The manuscript supplies the full interaction, probability and sample-cost arguments.

The characterization fixes the projections and varies rewards. The hybrid requires transfer control for its own solver policies. A separate construction preserves the original batch fits. Review corrected the shaped validation cost and the randomized-entry inequality and specified the base instances for the actor comparison.

OpenAI Codex prepared the argument and formalization. OpenAI GPT-6.2 Sol reviewed the mathematical claims, primary sources and literature and prepared the editorial notes. The verification record identifies the released Lean source. The researchers cited here are responsible for their own work and have not been asked to endorse this submission. Human technical review is pending. We make no priority claim.
