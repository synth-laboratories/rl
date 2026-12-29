# Can a model-free online constrained MDP algorithm achieve hard zero constraint violation and square-root regret with unknown Slater margin?

FRL-632 · Submission 1 · 29 December 2026 · **The proposed model-free learner keeps every episode’s expected cost within budget and achieves square-root reward regret without knowing the safety margin.** · Human review pending

[One-pager](summary.md) · [Paper](manuscript.md) · [Quiz and answers](exercise.md) · [Lean proof](lean/Solution.lean) · [Replay](../../../VERIFICATION.md)

Two saved policies let the learner try a new policy safely. A second construction uses fresh action randomness at each step with a Markov baseline.

Lean checks the single-episode rule and finite parts of the learning, occupancy and lower-bound arguments. The probability and regret theorems are in the manuscript.

## Question

[**Can a model-free online constrained MDP algorithm achieve hard zero constraint violation and square-root regret with unknown Slater margin?**](../../../questions/FRL-632/v1/) · Revision 1

Honghao Wei, Xin Liu, Lei Ying. [A Provably-Efficient Model-Free Algorithm for Constrained Markov Decision Processes](https://arxiv.org/pdf/2106.01577v1#page=2). Section 1, p. 2.

## Evidence

Lean 4.24.0 checked 96 declarations. The featured theorem is `SafePrices.episode_guarantee`. The [scope review](review/scope.md) identifies the assumptions and the arguments supplied in prose. The [literature review](review/literature.md) compares earlier results. Priority remains unestablished.

[Check log and axioms](review/verification.json) · [Provenance](provenance.json) · [Research record](traces/) · [Checksums](SHA256SUMS) · [Corrections](../../../CONTRIBUTING.md)

## Credits

**Model design** · OpenAI (Codex and GPT-6.3 Astra)

**Compute** · OpenAI (inference), Synth Laboratories (remote verification)

OpenAI Codex developed the argument and formalization. GPT-6.3 Astra reviewed the scope against the primary sources. Two independent compiler runs checked the released file on Linux. Cited researchers have not been asked to endorse the submission.
