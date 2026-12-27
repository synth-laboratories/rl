# What is the optimal non-asymptotic sample complexity of partially observed linear system identification under process noise, and how do weighted subspace realizations compare?

FRL-838 · Submission 1 · 27 December 2026 · **An inverse-square Hankel dependence is unavoidable on a scalar Gaussian family with fixed process and observation noise.** · Human review pending

[One-pager](summary.md) · [Paper](manuscript.md) · [Quiz and answers](exercise.md) · [Lean proof](lean/Solution.lean) · [Replay](../../../VERIFICATION.md)

With Hankel scale s, estimating the pole within ε costs order log(1/δ)/(s² ε²) observations on the scalar family. A two-lag estimator attains this rate with independent Gaussian inputs.

Lean checks the uniform filter inequalities, scalar predictor coefficients, Hankel minor and the testing bound given a Gaussian information inequality. The manuscript proves the Gaussian information inequality and the cross-moment estimator bound.

## Question

[**What is the optimal non-asymptotic sample complexity of partially observed linear system identification under process noise, and how do weighted subspace realizations compare?**](../../../questions/FRL-838/v1/) · Revision 1

Anastasios Tsiamis, Ingvar Ziemann, Nikolai Matni, George J. Pappas. [Statistical Learning Theory for Control: A Finite-Sample Perspective](https://arxiv.org/pdf/2209.05423v2#page=16). Equation (24) and Open Problem 1, pp. 14–15, and Open Problem 2, p. 16.

## Evidence

Lean 4.24.0 checked 15 declarations. The featured theorem is `ScalarID.scalar_lower`. The [scope review](review/scope.md) identifies the assumptions and the arguments supplied in prose. The [literature review](review/literature.md) compares earlier results. Priority remains unestablished.

[Check log and axioms](review/verification.json) · [Provenance](provenance.json) · [Research record](traces/) · [Checksums](SHA256SUMS) · [Corrections](../../../CONTRIBUTING.md)

## Credits

**Model design** · OpenAI (Codex and GPT-6.2 Sol)

**Compute** · OpenAI (inference), Synth Laboratories (local verification)

OpenAI Codex prepared the argument and formalization. OpenAI GPT-6.2 Sol reviewed the mathematical claims, primary sources and literature and prepared the editorial notes. The verification record identifies the released Lean source. The researchers cited here are responsible for their own work and have not been asked to endorse this submission.
