# Can an offline least-squares regression oracle achieve optimal contextual bandit regret under adversarial contexts?

FRL-635 · Submission 1 · 29 December 2026 · **No. Even when the learner knows every possible context, a polynomial number of offline fits can cost a power of the horizon in regret.** · Human review pending

[One-pager](summary.md) · [Paper](manuscript.md) · [Quiz and answers](exercise.md) · [Lean proof](lean/Solution.lean) · [Replay](../../../VERIFICATION.md)

The submission proposes matching regret bounds when each context has a fixed unordered pair of mean rewards. A separate lower bound on large public pools requires linearly many fits in the class size for sublinear regret.

Lean checks how adaptive query replies change when a row is removed, including the cost of stopping at a strict win. The full regret comparison uses the manuscript.

## Question

[**Can an offline least-squares regression oracle achieve optimal contextual bandit regret under adversarial contexts?**](../../../questions/FRL-635/v1/) · Revision 1

Dylan J. Foster, Alexander Rakhlin. [Beyond UCB: Optimal and Efficient Contextual Bandits with Regression Oracles](https://arxiv.org/pdf/2002.04926v1#page=15). Section 2.3, p. 8, and Section 5, p. 15.

## Evidence

Lean 4.24.0 checked 132 declarations. The featured theorem is `PublicPool.query_budget`. The [scope review](review/scope.md) identifies the assumptions and the arguments supplied in prose. The [literature review](review/literature.md) compares earlier results. Priority remains unestablished.

[Check log and axioms](review/verification.json) · [Provenance](provenance.json) · [Research record](traces/) · [Checksums](SHA256SUMS) · [Corrections](../../../CONTRIBUTING.md)

## Credits

**Model design** · OpenAI (Codex and GPT-6.3 Astra)

**Compute** · OpenAI (inference), Synth Laboratories (remote verification)

OpenAI Codex developed the argument and formalization. GPT-6.3 Astra reviewed the scope against the primary sources. Two independent compiler runs checked the released file on Linux. Cited researchers have not been asked to endorse the submission.
