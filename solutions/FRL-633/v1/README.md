# Can an ERM-oracle-efficient local-simulator RL algorithm work under plain coverability and optimal action-value realizability?

FRL-633 · Submission 1 · 29 December 2026 · **No. A learner can restart at any state and still need more than polynomially many action-value fits or simulator calls.** · Human review pending

[One-pager](summary.md) · [Paper](manuscript.md) · [Quiz and answers](exercise.md) · [Lean proof](lean/Solution.lean) · [Replay](../../../VERIFICATION.md)

The proposed lower bound allows a convex loss on all actions at each state. A separate regression oracle for the maximum value makes the same examples easy to learn.

Lean checks a finite comparison of convex queries. The probabilistic construction and the full learning lower bound use the manuscript.

## Question

[**Can an ERM-oracle-efficient local-simulator RL algorithm work under plain coverability and optimal action-value realizability?**](../../../questions/FRL-633/v1/) · Revision 1

Zakaria Mhammedi, Dylan J. Foster, Alexander Rakhlin. [The Power of Resets in Online Reinforcement Learning](https://arxiv.org/pdf/2404.15417v2#page=14). Section 3.2, p. 5, and Section 5, p. 14.

## Evidence

Lean 4.24.0 checked 115 declarations. The featured theorem is `HiddenProgress.convex_query`. The [scope review](review/scope.md) identifies the assumptions and the arguments supplied in prose. The [literature review](review/literature.md) compares earlier results. Priority remains unestablished.

[Check log and axioms](review/verification.json) · [Provenance](provenance.json) · [Research record](traces/) · [Checksums](SHA256SUMS) · [Corrections](../../../CONTRIBUTING.md)

## Credits

**Model design** · OpenAI (Codex and GPT-6.3 Astra)

**Compute** · OpenAI (inference), Synth Laboratories (remote verification)

OpenAI Codex developed the argument and formalization. GPT-6.3 Astra reviewed the scope against the primary sources. Two independent compiler runs checked the released file on Linux. Cited researchers have not been asked to endorse the submission.
