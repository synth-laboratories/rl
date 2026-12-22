# Research record

[Milestones and hashes](research.json) · [Provenance](../provenance.json) · [Scope](../review/scope.md) · [Prior work](../review/literature.md) · [Replay](../../../../VERIFICATION.md)

FrontierRL selected this question and developed the submission with access to the literature. The record describes the released materials, authorship and review limits. Internal drafts and transcripts remain private.

## Why the old and new scores must see the same candidates

The convergence question comes from the sampled denominator in the TD InfoNCE objective. In the [specified model](../../../../questions/FRL-453/v1/), the same comparison set supplies both the weight from the old table and the log score of the next one. The expected product retains information about that shared draw.

The [paper](../manuscript.md) begins with two candidate slots and a chain whose replay frequencies are stationary. Only mixed pairs can teach a preference. Expanding their probabilities turns a global fit into an affine transformation of two numbers. This separates a question about finding an optimum from a question about what repeated fitting predicts.

The [Lean file](../lean/Solution.lean) certifies the stationary instance, the exact fit, the geometric law, a constant counterexample and the behavior from every starting table. The [worked exercise](../exercise.md) recovers those numbers from first principles. The written extension goes on to examine what happens when the number of candidates grows. Independent reviews checked the source correspondence, computations, prior results and formal replay. Human review remains pending.
