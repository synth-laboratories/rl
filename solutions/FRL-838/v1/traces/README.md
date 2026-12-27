# Research record · FRL-838

[Question, revision 1](../../../../questions/FRL-838/v1/) · [Proof](../manuscript.md) · [Verification](../review/verification.json) · [Stage record](research.json)

With Hankel scale s, estimating the pole within ε costs order log(1/δ)/(s² ε²) observations on the scalar family. A two-lag estimator attains this rate with independent Gaussian inputs.

Lean checks the uniform filter inequalities, scalar predictor coefficients, Hankel minor and the testing bound given a Gaussian information inequality. The manuscript proves the Gaussian information inequality and the cross-moment estimator bound.

This is a scoped result for fixed-horizon independent Gaussian inputs and additive pole error. The positive-order comparison credits the earlier order-testing lower bound. Intrinsic-dimension guarantees and weighted subspace comparisons remain open.

OpenAI Codex prepared the argument and formalization. OpenAI GPT-6.2 Sol reviewed the mathematical claims, primary sources and literature and prepared the editorial notes. The verification record identifies the released Lean source. The researchers cited here are responsible for their own work and have not been asked to endorse this submission. Human technical review is pending. We make no priority claim.
