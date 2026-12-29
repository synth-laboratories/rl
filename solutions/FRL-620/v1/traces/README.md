# Research record · FRL-620

[Question, revision 1](../../../../questions/FRL-620/v1/) · [Proof](../manuscript.md) · [Verification](../review/verification.json) · [Stage record](research.json)

The method tries small offsets in controller coordinates, runs ordinary gradient steps, and retains the best stable result. The bound needs exact cost and gradient queries, including rejection of unstable trials. The constants can be large.

Lean checks the scalar obstruction in both time conventions, the minimal realization tangent identity and the schedule bound given compactness and local hypotheses. The control theory needed to verify those hypotheses is in prose.

Zheng and Tang already proved the continuous-time landscape result. Human technical review and priority remain pending.

OpenAI Codex developed the argument and formalization. GPT-6.3 Astra reviewed the scope against the primary sources. Two independent compiler runs checked the released file on Linux. Cited researchers have not been asked to endorse the submission. Human technical review is pending. We make no priority claim.
