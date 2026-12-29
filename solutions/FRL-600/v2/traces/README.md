# Research record · FRL-600

[Question, revision 1](../../../../questions/FRL-600/v1/) · [Proof](../manuscript.md) · [Verification](../review/verification.json) · [Stage record](research.json)

A single binary discounted process is proposed to require exp(N/polylog N) policy changes with high probability for every rule uniform at its chosen size. The paper extends the construction to most starting policies and to Random-Edge on linear programs over combinatorial cubes.

Lean checks components including the projection of genuine improvements, adaptive mark bounds, error repair, a maximal inequality for address lookup and the pivot sign. The construction and proof of the stronger lower bound are in the paper. The first submission has a separate formal proof of superpolynomial time.

[Previous submission and its proof](../../v1/) · 2026-12-27 · [Original credits](../../v1/provenance.json)

The original rule allows empty trials. The count here deletes them. Theorem 11 in the original source gives an exponential upper bound. The claim allows growing transition support and discounts tending to one. Human review and priority remain pending.

OpenAI Codex developed the argument and formalization. GPT-6.3 Astra reviewed the scope against the primary sources. Two independent compiler runs checked the released file on Linux. Cited researchers have not been asked to endorse the submission. Human technical review is pending. We make no priority claim.
