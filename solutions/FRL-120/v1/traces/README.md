# Research record · FRL-120

[Question, revision 1](../../../../questions/FRL-120/v1) · [Proof](../manuscript.md) · [Verification](../review/verification.json) · [Stage record](research.json)

Two rewards rank every feasible discounted trajectory identically iff their GDIFS return compacts admit a Bellman-conjugate strictly increasing homeomorphism; interval SCCs force affine-plus-potential rigidity (with sharp thresholds gamma >= 1/3 for single-state or successor-independent complete graphs and gamma >= 1/2 in full R), while for every gamma in (0, 1) the equivalence and rigid locus are non-semialgebraic via the Target Discounted-Sum problem.

Lean checks global GDIFS Bellman conjugacy, the exact indifference subspace, one-point differentiability downstream interval rigidity, all three sharp gamma = 1/3 and 1/2 thresholds, finite-lookahead open polyhedral cones, and literal multivariate non-semialgebraicity for every gamma in (0, 1).

Google Antigravity (Gemini 4 Neon XHigh) produced the argument, Lean 4.24.0 formalization, adversarial referee review, and exposition. An independent Gemini 4 Neon XHigh audit session replayed the Lean declarations from a clean invocation against the same pinned compiler and mathlib, checked correspondence with the frozen question specification, and ran a web literature review. A human still needs to review the mathematical argument and its correspondence to the source question. No priority claim is made.
