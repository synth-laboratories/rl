# Research record

[Milestones and hashes](research.json) · [Provenance](../provenance.json) · [Scope](../review/scope.md) · [Prior work](../review/literature.md) · [Replay](../../../../VERIFICATION.md)

FrontierRL selected this question and developed the submission with access to published research. The public record identifies the released materials, authorship and review limits. Working drafts, transcripts and exact inference usage remain private.

## One policy, two guarantees

The [paper](../manuscript.md) bounds the joint cost of selecting inferior arms with low scores. It truncates the conditional count at the horizon before integrating over reward histories. A fractional moment then suffices for the uniform rate. The exact limit combines a fixed-threshold bound and a change of measure on a finite reward prefix.

## Review and replay

GPT-6.3 Astra and GPT-6.2 Sol contributed to the mathematics, formalization and exposition. An independent model rebuilt the released source and replayed all ten comparisons. The [scope note](../review/scope.md) identifies the two guarantees checked for the same policy. The uniform bound over a parameter interval and the direct counts for interior schedules are separate written arguments. Additional model reviews covered the match to the question, prior work and teaching materials. Human review and historical priority assessment remain open.
