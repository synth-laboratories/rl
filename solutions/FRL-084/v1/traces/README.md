# Research record

[Milestones and hashes](research.json) · [Provenance](../provenance.json) · [Scope](../review/scope.md) · [Prior work](../review/literature.md) · [Replay](../../../../VERIFICATION.md)

The project that selected the question also developed the submission. The work was unblinded. These records identify the reviewed artifacts and the limits of the checks. They exclude drafts, model transcripts, private infrastructure and exact inference usage.

## From estimating a total to choosing a policy

The analysis began with transitions unaffected by the action. The general case also has to learn where a policy will go. A model used for exploration can be inaccurate on rare paths. The proposed algorithm chooses one policy for the two fresh data blocks in an epoch. It uses the residual of a path prediction to estimate action advantages, and then updates a nonnegative score for each decision.

An early verification established several deterministic inequalities. The release goes further. It covers the sampling and concentration arguments, the successive policies under their own history law, arbitrary bounded reward distributions and a finite readout. The model uses a fixed terminal label and the proof includes the relation to the ordinary observation process. A randomized shift makes the learner robust to an approximate reading of the sum, even when the sum has atoms on bin boundaries.

## Computation

An abstract choice of an optimal flow leaves the computation unspecified. The construction fixes ties, proves that correct linear optimizers give the same result and supplies bounds for a schedule of calls. The paper describes how to implement that schedule and bound every intermediate rational representation on all histories. This last bit-time argument uses a classical exact linear programming theorem. It is written separately from the Lean certificate.

## Review and replay

Follow the [verification guide](../../../../VERIFICATION.md) with FRL-084 selected. Compare the archived question to the hypotheses, in particular conditional independence and state visibility. In the [paper](../manuscript.md), check the variance estimate in equation (9), the use of fresh batches, the first test in design and the implementation cost of objective ties. The [exercise](../exercise.md) shows why conditioning on the state needs fresh action randomness.

GPT-6.3 Astra and GPT-6.2 Sol contributed to the work. Separate model sessions reviewed the statement, related results, statistical proof, implementation and explanatory materials. An isolated compiler replay of the released source reproduced the nine axiom reports using the pinned compiler and prebuilt dependencies. These checks share assumptions and may have correlated errors. Human technical review and independent confirmation of priority remain outstanding.
