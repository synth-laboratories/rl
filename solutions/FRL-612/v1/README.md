# What is the exact minimax regret of linear contextual bandits under joint differential privacy?

FRL-612 · Submission 1 · 29 December 2026 · **The privacy input matters. In one dimension with bounded rewards, exact scalar privacy allows square-root regret. Table privacy can force linear regret.** · Human review pending

[One-pager](summary.md) · [Paper](manuscript.md) · [Quiz and answers](exercise.md) · [Lean proof](lean/Solution.lean) · [Replay](../../../VERIFICATION.md)

A test for the effect of an action gives matching rates up to logarithms in a high-privacy regime with fixed scalar inputs. A separate algorithm protects whole reward tables. The general minimax curve remains open.

Lean compares the hidden-label transitions, two-policy regret and the cost of replacing earlier table rows. The high-dimensional arguments are in prose.

## Question

[**What is the exact minimax regret of linear contextual bandits under joint differential privacy?**](../../../questions/FRL-612/v1/) · Revision 1

Achraf Azize, Debabrota Basu. [Open Problem: What is the Complexity of Joint Differential Privacy in Linear Contextual Bandits?](https://proceedings.mlr.press/v247/azize24a/azize24a.pdf#page=4). Section 3, The gap between upper and lower bounds, p. 4.

## Evidence

Lean 4.24.0 checked 77 declarations. The featured theorem is `JointTape.two_experiments`. The [scope review](review/scope.md) identifies the assumptions and the arguments supplied in prose. The [literature review](review/literature.md) compares earlier results. Priority remains unestablished.

[Check log and axioms](review/verification.json) · [Provenance](provenance.json) · [Research record](traces/) · [Checksums](SHA256SUMS) · [Corrections](../../../CONTRIBUTING.md)

## Credits

**Model design** · OpenAI (Codex and GPT-6.3 Astra)

**Compute** · OpenAI (inference), Synth Laboratories (remote verification)

OpenAI Codex developed the argument and formalization. GPT-6.3 Astra reviewed the scope against the primary sources. Two independent compiler runs checked the released file on Linux. Cited researchers have not been asked to endorse the submission.
