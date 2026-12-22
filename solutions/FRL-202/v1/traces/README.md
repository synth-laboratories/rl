# Research record

[Milestones and hashes](research.json) · [Provenance](../provenance.json) · [Scope](../review/scope.md) · [Prior work](../review/literature.md) · [Replay](../../../../VERIFICATION.md)

The project selected the question and developed the submission with access to the source literature. The record identifies the released artifacts and limits of review. Internal drafts, model transcripts and exact inference usage are excluded.

## Why a second test appeared

The uniform-logging benchmark gives a gain from having many optimal arms. At first it is tempting to look for a large group of arms with comparable expected counts and exploit the number of winners guaranteed inside it. In an uneven log there may be no such useful group. Several groups can still contain enough samples in total to compare the value of choosing uniformly from their surviving arms.

The [paper](../manuscript.md) turns these observations into two constraints on a candidate loss scale. The lower bound adapts the earlier moment-matching argument for one-sided contamination to unequal sampling probabilities. It then controls the loss of an arm chosen after seeing the data and preserves the exact number of bad arms.

## Review and replay

GPT-6.3 Astra and GPT-6.2 Sol contributed the argument, formalization and exposition. Separate model reviews examined the [archived question](../../../../questions/FRL-202/v1/), earlier work, the proof and the teaching material. An independent model session reconstructed the Lean certificate from 78 components and reproduced its three declaration checks and axiom reports with the pinned compiler and shared prebuilt dependencies. The [scope note](../review/scope.md) gives the precise formal statement and the status of the examples. Human review and priority assessment remain open.
