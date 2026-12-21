# Research record

[Stages and hashes](research.json) · [Provenance](../provenance.json) · [Scope](../review/scope.md) · [Prior work](../review/literature.md) · [Replay](../../../../VERIFICATION.md)

The same project selected the question and sought the answer. This is direct, unblinded research. The supplied research record gives a sequence of milestones and a way to check the released evidence. It contains no hidden reasoning, unpublished drafts, machine paths or private session identifiers.

## From a stationary point to a dynamical statement

The early mathematical draft used the analytic gradient-flow characterization of stable extrema. It also identified a one-plane obstruction. A proof that a small rotation raises the score does not by itself establish dynamical escape. A linearized check can also miss vanishing curvature. The released proof addresses both issues directly with an escape estimate for non-invariant projectors and an exact plane flow for the marginal case.

The first verified projector theorem assumed a supplied forward flow. It still needed a connection to actual encoder frames and a proof of existence. The final source lifts projectors to frames, proves projector path uniqueness, obtains forward existence using compactness and local ODE theory, and checks the frame theorem with the attained maximum of the averaged score. Four named checks at the end of the file bind these stages to their statements.

## Reproducing the checks

Follow the [archive verification guide](../../../../VERIFICATION.md) with FRL-086 selected. Check the frozen question digest against the stated archive revision. Inspect the formal definitions, especially the pair of distinct joint profiles and the all-future-times stability test. Compare the averaged score and the sign of the differential equation with the published paper. Run the two-state calculations in the exercise and compare with the separate four-state calculation.

The work used GPT-6.3 Astra and GPT-6.2 Sol for mathematical research, formalization and review. Model-generated specialist assessments checked the match to the source, the nearest prior results and the mathematical exposition. These assessments are subject to correlated errors. No human technical review is recorded, and priority remains unestablished.
