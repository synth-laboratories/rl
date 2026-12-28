# Can one expert action per visit suffice for agnostic online imitation?

FRL-851 · Submission 1 · 28 December 2026 · **Yes. One clean label per visit suffices.** · Human review pending

[One-pager](summary.md) · [Paper](manuscript.md) · [Quiz and answers](exercise.md) · [Lean proof](lean/Solution.lean) · [Replay](../../../VERIFICATION.md)

Yes. The learner can return one candidate even when the expert lies outside the class. The trajectory error is at most a constant times the best available error plus an estimation term that decreases inversely with the number of episodes. The bound has no horizon factor.

Lean checks finite overlap and comparison inequalities, the weight analysis and the final clean error calculation under the stated certificates. The manuscript gives the sampling construction, probability argument, known-noise results and lower bounds.

## Question

[**Can one expert action per visit suffice for agnostic online imitation?**](../../../questions/FRL-851/v1/) · Revision 1

Donghoon Lee, Hyeonwoo Gil, Shinjin Kang. [The Price of Noise in Online Imitation Learning](https://arxiv.org/pdf/2612.38141v1#page=17). Section 6, Discussion and Conclusion, third open question, p. 17. observation protocol in §3.1, p. 6.

## Evidence

Lean 4.24.0 checked 54 declarations. The featured theorem is `FrontierRL.Agnostic.cleanEstimate`. The [scope review](review/scope.md) identifies the assumptions and the arguments supplied in prose. The [literature review](review/literature.md) compares earlier results. Priority remains unestablished.

[Check log and axioms](review/verification.json) · [Provenance](provenance.json) · [Research record](traces/) · [Checksums](SHA256SUMS) · [Corrections](../../../CONTRIBUTING.md)

## Credits

**Model design** · OpenAI (Codex and GPT-6.2 Sol)

**Compute** · OpenAI (inference), Synth Laboratories (local verification)

OpenAI Codex prepared the argument and formalization. OpenAI GPT-6.2 Sol reviewed the mathematical claims, primary sources and literature. The verification record identifies the released Lean source. The researchers cited here are responsible for their own work and have not been asked to endorse this submission.
