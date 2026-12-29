# Research record · FRL-636

[Question, revision 1](../../../../questions/FRL-636/v1/) · [Proof](../manuscript.md) · [Verification](../review/verification.json) · [Stage record](research.json)

A model-free learner compares fresh policies with its main policy over the same intervals. The sum of squared confidence widths limits the cost of changes missed by short tests.

Lean checks finite width, drift and sampling calculations. The concentration, adaptation and minimax arguments are in the manuscript.

The matching result assumes starts fixed in advance and an explicit polynomial sample threshold. The all-sample upper bound remains open. Human review and priority are pending.

OpenAI Codex developed the argument and formalization. GPT-6.3 Astra reviewed the scope against the primary sources. Two independent compiler runs checked the released file on Linux. Cited researchers have not been asked to endorse the submission. Human technical review is pending. We make no priority claim.
