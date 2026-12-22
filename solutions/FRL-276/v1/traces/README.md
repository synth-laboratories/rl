# Research record

[Milestones and hashes](research.json) · [Provenance](../provenance.json) · [Scope](../review/scope.md) · [Prior work](../review/literature.md) · [Replay](../../../../VERIFICATION.md)

The project selected the question and developed the submission with access to its source material. The records identify the released artifacts and the limits of the review. Internal drafts, model transcripts and exact inference usage are excluded.

## Following one destination through the estimate

The question asks whether a global measure of visitation imbalance can be replaced by local ratios. The proof treats samples from a given state and samples arriving at that state separately. To handle arrivals we express each transition as a binary hit and an independent alternative destination. The second ingredient is a clipping estimate that holds at every radius. This lets the proof use a radius determined by the fitted singular vectors without assuming it was fixed in advance.

The [manuscript](../manuscript.md) combines these ingredients with perturbation bounds for a shifted resolvent and both singular subspaces. The corridor example checks that a smaller sampling penalty can make a difference even after accounting for the population singular gap and the maximum row size.

## Review and replay

GPT-6.3 Astra and GPT-6.2 Sol contributed the argument, formalization and exposition. Separate model reviews checked the [archived statement](../../../../questions/FRL-276/v1/), earlier work, the mathematics and the teaching material. An independent model session rebuilt the Lean source from 32 components and reproduced all 33 declaration checks and axiom reports with the pinned compiler and shared prebuilt dependencies. The [scope note](../review/scope.md) lists the hypotheses of the formal reduction and the steps supplied in writing. Human review and priority assessment remain open.
