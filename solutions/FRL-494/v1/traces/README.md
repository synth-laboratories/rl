# Research record

[Milestones and hashes](research.json) · [Provenance](../provenance.json) · [Scope](../review/scope.md) · [Prior work](../review/literature.md) · [Replay](../../../../VERIFICATION.md)

FrontierRL selected this question and developed the submission with access to the literature. This record describes the public evidence, attribution and limits of the result.

## Holding training fixed

[Li and Zhang's conjecture](../../../../questions/FRL-494/v1/) concerns the logarithmic factor in WARM-STAGGER's offline guarantee. We traced the use of stage-wise tuples in their proof and asked what happens if different policies can make irreversible mistakes in different places.

A family of games with one bad alternative per room separates choosing once per episode from choosing on every move. Any sequence of training labels rules out too few alternatives. We compared the two deployment rules at the same pre-update pools, including the final uniform choice of a training round.

The [Lean certificate](../lean/Solution.lean) verifies the filtering, likelihood updates, value recursions and strict contradiction for every candidate constant. The role of the random training procedure is addressed through a bound for all histories.

The [paper](../manuscript.md) also computes the learning curve by counting surviving alternatives. A second construction draws a subset of bad alternatives at the start of each episode. This matches the order of a bound obtained by grouping policy sequences according to their distinct indices. These extensions are written mathematics. The table evaluates a finite recurrence without sampling.
