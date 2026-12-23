# Research record · FRL-580

[Question, revision 1](../../../../questions/FRL-580/v1) · [Proof](../manuscript.md) · [Verification](../review/verification.json) · [Stage record](research.json)

Check the reference Gaussian before comparing rates. Replacing its limiting covariance by the variance of the weighted finite sum changes the leading term. Markov dependence also survives on independent states if consecutive transitions share an endpoint.

The proof separates the weighted innovation sum from the nonlinear effect of multiplying the current matrix by a past error. Compare their shift and covariance coefficients with the earlier papers. The formal theorem identifies the exact convex-set constant conditional on a uniform expansion. Its interpretation depends on the analytic remainder proof.

The source question predates this edition. We prepared the catalogue entry and this proposed answer together. The archive records the question first so that the submission has a fixed statement.

OpenAI Codex produced the argument, Lean source and exposition. The precise solver variant, sampler and inference consumption were unavailable. Separate GPT-6.2 Sol sessions checked scope, earlier work and the formal declarations. The replays used the same local compiler and mathlib. A human still needs to review the mathematical argument and its correspondence to the source question. No priority claim is made.
