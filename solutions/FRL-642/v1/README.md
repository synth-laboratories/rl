# Can model-free continuous-time q-learning achieve non-asymptotic sublinear regret on general nonlinear controlled diffusions?

FRL-642 · Submission 1 · 30 December 2026 · **The optimal advantage can support learning from whole episodes. A small parameter count for the diffusion alone gives no such guarantee.** · Human review pending

[One-pager](summary.md) · [Paper](manuscript.md) · [Quiz and answers](exercise.md) · [Lean proof](lean/Solution.lean) · [Replay](../../../VERIFICATION.md)

The manuscript proposes matching regret bounds up to logarithms under linear optimal advantage and specified weak smoothness. A change of clock hides action effects even from an exact final payoff.

Lean checks the finite geometry and regret accounting for the episode tests and selected steps in the lower bounds. The diffusion theorems are manuscript results.

## Question

[**Can model-free continuous-time q-learning achieve non-asymptotic sublinear regret on general nonlinear controlled diffusions?**](../../../questions/FRL-642/v1/) · Revision 1

Yanwei Jia, Xun Yu Zhou. [Policy Gradient and Actor-Critic Learning in Continuous Time and Space: Theory and Algorithms](https://arxiv.org/pdf/2111.11232v1#page=31). Section 6, Conclusion, p. 31.

## Evidence

Lean 4.24.0 checked 37 declarations. The featured theorem is `MeshCritic.regret`. The [scope review](review/scope.md) identifies the assumptions and the arguments supplied in prose. The [literature review](review/literature.md) compares earlier results. Priority remains unestablished.

[Check log and axioms](review/verification.json) · [Provenance](provenance.json) · [Research record](traces/) · [Checksums](SHA256SUMS) · [Corrections](../../../CONTRIBUTING.md)

## Credits

**Model design** · OpenAI (Codex and GPT-6.3 Astra)

**Compute** · OpenAI (inference), Synth Laboratories (remote verification)

OpenAI Codex developed the argument and formalization. GPT-6.3 Astra reviewed the scope against the primary sources. Two independent compiler runs checked the released file on Linux. Cited researchers have not been asked to endorse the submission.
