# Research record · FRL-518

[Question, revision 1](../../../../questions/FRL-518/v1) · [Proof](../manuscript.md) · [Verification](../review/verification.json) · [Stage record](research.json)

The proof pools adjacent rows before reversing an order. Directly swapping deterministic comparisons can give infinite divergence. The upper bound verifies proposed comparisons while a general method runs in parallel. Losing the second method would jeopardize correctness away from the target instance. The manuscript compares this notion of optimality with the earlier judge-averaged rate and a uniform search guarantee.

OpenAI Codex produced the argument, Lean source and exposition. The precise solver variant, sampler and inference consumption were unavailable. Separate GPT-6.2 Sol sessions checked scope, earlier work and replay. The same local compiler and mathlib build were used for the independent replay. These checks establish reproducibility of the listed declarations. Human mathematical review, reader confirmation and priority assessment remain pending.
