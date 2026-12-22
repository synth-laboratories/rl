# Research record

[Milestones and hashes](research.json) · [Provenance](../provenance.json) · [Scope](../review/scope.md) · [Prior work](../review/literature.md) · [Replay](../../../../VERIFICATION.md)

The project selected the question and developed the submission with access to the source literature. The records identify the released artifacts and the limits of review. Internal drafts, model transcripts and exact inference usage are excluded.

## How long can two fair coins keep the experiment running?

A previously published example keeps an unlucky best arm out of the competition forever under a different confidence rule. In LUCB1 the global clock widens the interval of an ignored arm. We asked how many unfavorable samples the best arm would need to stay out for a given time. A logarithmic number suffices.

The [manuscript](../manuscript.md) develops that observation in two ways. Counting balanced strings of coin flips gives enough probability to answer the [archived question](../../../../questions/FRL-316/v1/). Looking backward from a late round identifies a pair of frequently sampled arms. This gives a way to classify long runs and price the simultaneous downward deviations of all stronger arms.

## Review and replay

GPT-6.3 Astra and GPT-6.2 Sol contributed the argument, formalization and exposition. Separate model reviews considered the statement, earlier work, mathematics and teaching material. An independent session reconstructed the Lean source from eight components and reproduced all seven declarations and axiom reports with the pinned compiler and shared prebuilt dependencies. The [scope note](../review/scope.md) explains the finite probability model. The full classification and decay exponent are written results. Human review and priority assessment remain open.
