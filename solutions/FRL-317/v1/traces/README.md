# Research record

[Milestones and hashes](research.json) · [Provenance](../provenance.json) · [Scope](../review/scope.md) · [Prior work](../review/literature.md) · [Replay](../../../../VERIFICATION.md)

The project selected the question and developed the submission with access to the source literature. The records identify the released artifacts and limits of review. Internal drafts, model transcripts and exact inference usage are excluded.

## Two ways to control the error

The [question](../../../../questions/FRL-317/v1/) compares a learned allocation with one that knows the variances. Our first argument splits the errors according to the final sample counts. A union over deterministic prefix lengths avoids having to assume that conditioning on a random count preserves a Gaussian law. It suffices to control a fixed allocation error at an exponential rate.

Wu and Zhou proved a stronger conditional identity for variance-based sampling. Using that result changes what we can ask. The [second proof](../manuscript.md) controls fluctuations of the count on a square-root scale and compares the full error probability to the ideal normal tail at every budget. The likelihood of those fluctuations matters because a very poor split can dominate the error.

## Review and replay

GPT-6.3 Astra and GPT-6.2 Sol contributed the argument, formalization and exposition. Separate model reviews examined the source, earlier results, mathematics and teaching material. An independent session reconstructed the Lean certificate from 17 components and reproduced eight declaration comparisons and axiom reports with the pinned compiler and shared prebuilt dependencies. The [scope note](../review/scope.md) separates the formal probability inequality from the Gaussian model construction and stronger written theorem. Human review and priority assessment remain open.
