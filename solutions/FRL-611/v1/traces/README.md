# Research record · FRL-611

[Question, revision 1](../../../../questions/FRL-611/v1/) · [Proof](../manuscript.md) · [Verification](../review/verification.json) · [Stage record](research.json)

On one active coordinate, expected clipped loss is at least T/4 for 4T² ≤ d. The proposed raw loss law has order √d without ridge. An alternative cutoff respects the same ranking and reaches logarithmic loss for each fixed sparse target.

Lean checks the finite sign bound for each fixed coordinate, including a probability guarantee and the penalty dependence. It also checks the optimal cutoff given the target coordinate. The asymptotic curves and unknown-target guarantees are in prose.

The cutoff uses a fixed sparsity bound. Sharp leading constants concern fixed targets and independent inputs. The Gaussian coordinate refinement is for refits respecting the ranking. Human review and priority remain pending.

OpenAI Codex developed the argument and formalization. GPT-6.3 Astra reviewed the scope against the primary sources. Two independent compiler runs checked the released file on Linux. Cited researchers have not been asked to endorse the submission. Human technical review is pending. We make no priority claim.
