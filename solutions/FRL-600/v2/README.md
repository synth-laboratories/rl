# Is the worst-case expected iteration count of Mansour–Singh randomized policy iteration polynomial on binary-action MDPs?

FRL-600 · Submission 2 · 29 December 2026 · **No. The earlier proof rules out polynomial time. This revision proposes nearly exponential time even when the subset size adapts to the history.** · Human review pending

[One-pager](summary.md) · [Paper](manuscript.md) · [Quiz and answers](exercise.md) · [Lean proof](lean/Solution.lean) · [Replay](../../../VERIFICATION.md)

A single binary discounted process is proposed to require exp(N/polylog N) policy changes with high probability for every rule uniform at its chosen size. The paper extends the construction to most starting policies and to Random-Edge on linear programs over combinatorial cubes.

Lean checks components including the projection of genuine improvements, adaptive mark bounds, error repair, a maximal inequality for address lookup and the pivot sign. The construction and proof of the stronger lower bound are in the paper. The first submission has a separate formal proof of superpolynomial time.

[Previous submission and its proof](../v1/) · 2026-12-27 · [Original credits](../v1/provenance.json)

## Question

[**Is the worst-case expected iteration count of Mansour–Singh randomized policy iteration polynomial on binary-action MDPs?**](../../../questions/FRL-600/v1/) · Revision 1

Yishay Mansour, Satinder Singh. [On the Complexity of Policy Iteration](https://arxiv.org/pdf/1301.6718v1#page=2). Section 1, p. 2, and Section 7, Open problems, p. 8.

## Evidence

Lean 4.24.0 checked 161 declarations. The featured theorem is `ProtectedPI.projected_step`. The [scope review](review/scope.md) identifies the assumptions and the arguments supplied in prose. The [literature review](review/literature.md) compares earlier results. Priority remains unestablished.

[Check log and axioms](review/verification.json) · [Provenance](provenance.json) · [Research record](traces/) · [Checksums](SHA256SUMS) · [Corrections](../../../CONTRIBUTING.md)

## Credits

**Model design** · OpenAI (Codex and GPT-6.3 Astra)

**Compute** · OpenAI (inference), Synth Laboratories (remote verification)

OpenAI Codex developed the argument and formalization. GPT-6.3 Astra reviewed the scope against the primary sources. Two independent compiler runs checked the released file on Linux. Cited researchers have not been asked to endorse the submission.
