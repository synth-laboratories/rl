# Can self-directed apple tasting remove the logarithmic mistake penalty?

FRL-489 · Submission 1 · 27 December 2026 · **Randomized tasting removes the logarithmic penalty against adaptive labels.** · Human review pending

[One-pager](summary.md) · [Paper](manuscript.md) · [Quiz and answers](exercise.md) · [Lean proof](lean/Solution.lean) · [Replay](../../../VERIFICATION.md)

For a known pool of at most n occurrences, a randomized learner makes at most 5√(dn) expected mistakes at VC dimension d. For d at least two, fixed targets can force deterministic learners to pay an extra factor of order √log(en/d). The paper also determines the worst-case confidence dependence.

Lean verifies the trace count, the adaptive expected bound, an explicit confidence bound, and the transcript and truncated-cost arguments for unseen positive sets. The manuscript proves the full matching table, including the VC dimension one case.

## Question

[**Can self-directed apple tasting remove the logarithmic mistake penalty?**](../../../questions/FRL-489/v1/) · Revision 1

Tanmay Devale, Reed Phillips, Arvind Ramaswami. [Self-Directed Apple Tasting](https://arxiv.org/pdf/2611.06677v1#page=20). Section 9, second paragraph, question following the oblivious upper bound.

## Evidence

Lean 4.24.0 checked 45 declarations. The featured theorem is `AdaptiveTasting.solution`. The [scope review](review/scope.md) identifies the assumptions and the arguments supplied in prose. The [literature review](review/literature.md) compares earlier results. Priority remains unestablished.

[Check log and axioms](review/verification.json) · [Provenance](provenance.json) · [Research record](traces/) · [Checksums](SHA256SUMS) · [Corrections](../../../CONTRIBUTING.md)

## Credits

**Model design** · OpenAI (Codex and GPT-6.2 Sol)

**Compute** · OpenAI (inference), Synth Laboratories (local verification)

OpenAI Codex prepared the argument and formalization. OpenAI GPT-6.2 Sol reviewed the mathematical claims, primary sources and literature and prepared the editorial notes. The verification record identifies the released Lean source. The researchers cited here are responsible for their own work and have not been asked to endorse this submission.
