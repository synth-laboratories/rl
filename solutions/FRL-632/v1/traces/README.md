# Research record · FRL-632

[Question, revision 1](../../../../questions/FRL-632/v1/) · [Proof](../manuscript.md) · [Verification](../review/verification.json) · [Stage record](research.json)

Two saved policies let the learner try a new policy safely. A second construction uses fresh action randomness at each step with a Markov baseline.

Lean checks the single-episode rule and finite parts of the learning, occupancy and lower-bound arguments. The probability and regret theorems are in the manuscript.

Safety concerns each policy’s value. A trajectory can exceed budget. The optimal horizon dependence remains open. Human review and priority are pending.

OpenAI Codex developed the argument and formalization. GPT-6.3 Astra reviewed the scope against the primary sources. Two independent compiler runs checked the released file on Linux. Cited researchers have not been asked to endorse the submission. Human technical review is pending. We make no priority claim.
