# Research record · FRL-619

[Question, revision 1](../../../../questions/FRL-619/v1/) · [Proof](../manuscript.md) · [Verification](../review/verification.json) · [Stage record](research.json)

A proposed one-pass estimator uses O(SA) words. On rapidly mixing examples with shrinking gaps, every estimator can pay an extra factor of order √S. A separate matrix test predicts when ties slow down ordinary averaging.

Lean checks the separation in the reduced experiment, its Bellman and variance calculations, and finite steps of the upper and averaging arguments. The trajectory reduction, streaming bounds, local limits and full matrix criterion are in prose.

The positive bound allows dependence on the smallest positive gap and uses a known time horizon. The lower bound varies the instance with the horizon. Human review and priority remain pending.

OpenAI Codex developed the argument and formalization. GPT-6.3 Astra reviewed the scope against the primary sources. Two independent compiler runs checked the released file on Linux. Cited researchers have not been asked to endorse the submission. Human technical review is pending. We make no priority claim.
