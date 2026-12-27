# What is the sharp horizon–particle frontier, N-rate, and weaker-than-χ^2 accuracy law for parallel particle filtering with imperfect process verifiers?

FRL-800 · Submission 1 · 27 December 2026 · **Ordinary multinomial resampling needs a population linear in the horizon even with exact process values.** · Human review pending

[One-pager](summary.md) · [Paper](manuscript.md) · [Quiz and answers](exercise.md) · [Lean proof](lean/Solution.lean) · [Replay](../../../VERIFICATION.md)

For bounded average verifier error, arbitrary myopic filters need and attain order H²/log²(eH) particles for constant accuracy. Under exact scores the worst-case error for ordinary multinomial resampling is of order min(1, H/N).

Lean proves an explicit two-sided bound for a finite exact-score filter, a general upper bound under a one-step balance identity, the adaptive hidden-word counting inequality and the staggered coverage budget. The manuscript proves the statistical reductions and joint rates.

## Question

[**What is the sharp horizon–particle frontier, N-rate, and weaker-than-χ^2 accuracy law for parallel particle filtering with imperfect process verifiers?**](../../../questions/FRL-800/v1/) · Revision 1

Noah Golowich, Carles Domingo-Enrich, Fan Chen, Dhruv Rohatgi, Dylan J. Foster, Raghav Singhal, Akshay Krishnamurthy. [Reject, Resample, Repeat: Understanding Parallel Reasoning in Language Model Inference](https://arxiv.org/pdf/2603.07887v1#page=12). Section 5, p. 12, Theorems 3.2–3.9 and Footnote 5, pp. 6–8, and Remark F.3, p. 31.

## Evidence

Lean 4.24.0 checked 60 declarations. The featured theorem is `ParticleBias.matched_exact_bias`. The [scope review](review/scope.md) identifies the assumptions and the arguments supplied in prose. The [literature review](review/literature.md) compares earlier results. Priority remains unestablished.

[Check log and axioms](review/verification.json) · [Provenance](provenance.json) · [Research record](traces/) · [Checksums](SHA256SUMS) · [Corrections](../../../CONTRIBUTING.md)

## Credits

**Model design** · OpenAI (Codex and GPT-6.2 Sol)

**Compute** · OpenAI (inference), Synth Laboratories (local verification)

OpenAI Codex prepared the argument and formalization. OpenAI GPT-6.2 Sol reviewed the mathematical claims, primary sources and literature and prepared the editorial notes. The verification record identifies the released Lean source. The researchers cited here are responsible for their own work and have not been asked to endorse this submission.
