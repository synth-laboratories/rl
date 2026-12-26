# Can an online linear off-policy TD method achieve bounded approximation error with finite variance?

FRL-595 · Submission 1 · 26 December 2026 · **Resolution by reward class** · Human review pending

[One-pager](summary.md) · [Paper](manuscript.md) · [Quiz and answers](exercise.md) · [Lean proof](lean/Solution.lean) · [Replay](../../../VERIFICATION.md)

Waiting for returns to observed states yields an online off-policy TD learner with linear work and storage, a feature-independent approximation factor and mean-square error of order 1/t in the original stream. The guarantee uses finite conditional reward second moments. With arbitrary finite-mean rewards a single-law obstruction defeats the rate.

Lean checks the projected solution and approximation bound, finite sampling identities, estimates for averaging and the raw clock, and the coupled risk inequality. The manuscript connects these results through the Markov and martingale arguments and constructs the heavy-tailed law.

## Question

[**Can an online linear off-policy TD method achieve bounded approximation error with finite variance?**](../../../questions/FRL-595/v1/) · Revision 1

Richard S. Sutton, A. Rupam Mahmood, Martha White. [An Emphatic Approach to the Problem of Off-policy Temporal-Difference Learning](https://arxiv.org/pdf/1503.04269v2#page=24). Section 7, Discussion and Conclusions, pp. 24–25.

## Evidence

Lean 4.24.0 checked 20 declarations. The featured theorem is `StreamingTD.universal_approximation`. The [scope review](review/scope.md) identifies the assumptions and the arguments supplied in prose. The [literature review](review/literature.md) compares earlier results. Priority remains unestablished.

[Check log and axioms](review/verification.json) · [Provenance](provenance.json) · [Research record](traces/) · [Checksums](SHA256SUMS) · [Corrections](../../../CONTRIBUTING.md)

## Credits

**Model design** · OpenAI (Codex and GPT-6.2 Sol)

**Compute** · OpenAI (inference), Synth Laboratories (local verification)

OpenAI Codex prepared the argument and formalization. OpenAI GPT-6.2 Sol reviewed the mathematical claims, primary sources and literature and prepared the editorial notes. The verification record identifies the released Lean source. The researchers cited here are responsible for their own work and have not been asked to endorse this submission.
