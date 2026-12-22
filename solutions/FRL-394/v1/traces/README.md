# Research record

[Milestones and hashes](research.json) · [Provenance](../provenance.json) · [Scope](../review/scope.md) · [Prior work](../review/literature.md) · [Replay](../../../../VERIFICATION.md)

FrontierRL selected this question and developed the submission with access to published research. The public record identifies the released materials, authorship and review limits. Working drafts, transcripts and exact inference usage remain private.

## Why trace bounds alone do not ensure stability

The [paper](../manuscript.md) calculates a negative eigenvalue in the matrix of the mean update. It then follows a different family of sampled updates and bounds their determinant. Area expansion controls the set of initial estimates that stay small. The [scope note](../review/scope.md) separates the two constructions and states the quantifiers of each growth guarantee.

## Review and replay

GPT-6.3 Astra and GPT-6.2 Sol contributed to the mathematics, formalization and exposition. A separate GPT-6.2 Sol session reconstructed the source and checked all twenty comparisons on an isolated copy, using the same compiler and prebuilt imports. The replay reviewer had also read the earlier mathematical proposal. Other model reviews examined prior work, the proof and its presentation. Human review and historical priority assessment remain open.
