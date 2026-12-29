# Can streaming asynchronous Markovian Q-learning match the instance-optimal local minimax l_∞ rate?

FRL-619 · Submission 1 · 29 December 2026 · **Yes with a gap-dependent remainder. No uniform remainder of smaller order than the leading term works, even with unique optimal actions.** · Human review pending

[One-pager](summary.md) · [Paper](manuscript.md) · [Quiz and answers](exercise.md) · [Lean proof](lean/Solution.lean) · [Replay](../../../VERIFICATION.md)

A proposed one-pass estimator uses O(SA) words. On rapidly mixing examples with shrinking gaps, every estimator can pay an extra factor of order √S. A separate matrix test predicts when ties slow down ordinary averaging.

Lean checks the separation in the reduced experiment, its Bellman and variance calculations, and finite steps of the upper and averaging arguments. The trajectory reduction, streaming bounds, local limits and full matrix criterion are in prose.

## Question

[**Can streaming asynchronous Markovian Q-learning match the instance-optimal local minimax l_∞ rate?**](../../../questions/FRL-619/v1/) · Revision 1

Wenlong Mou, Ashwin Pananjady, Martin J. Wainwright, Peter L. Bartlett. [Optimal and instance-dependent guarantees for Markovian linear stochastic approximation](https://arxiv.org/pdf/2112.12770v2#page=46). Section 6, Discussion, p. 46.

## Evidence

Lean 4.24.0 checked 80 declarations. The featured theorem is `StreamQ.uniform_separation`. The [scope review](review/scope.md) identifies the assumptions and the arguments supplied in prose. The [literature review](review/literature.md) compares earlier results. Priority remains unestablished.

[Check log and axioms](review/verification.json) · [Provenance](provenance.json) · [Research record](traces/) · [Checksums](SHA256SUMS) · [Corrections](../../../CONTRIBUTING.md)

## Credits

**Model design** · OpenAI (Codex and GPT-6.3 Astra)

**Compute** · OpenAI (inference), Synth Laboratories (remote verification)

OpenAI Codex developed the argument and formalization. GPT-6.3 Astra reviewed the scope against the primary sources. Two independent compiler runs checked the released file on Linux. Cited researchers have not been asked to endorse the submission.
