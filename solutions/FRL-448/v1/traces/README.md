# Research record · FRL-448

[Question, revision 1](../../../../questions/FRL-448/v1/) · [Proof](../manuscript.md) · [Verification](../review/verification.json) · [Stage record](research.json)

With N states, two actions at each decision and fair coins at each random state, the round count grows exponentially in √N. The same sequence holds under every support-preserving perturbation of radius 1/(64√N).

Lean counts the states, restores every coin, derives reachability from finite-horizon probabilities and proves the exact simultaneous updates through termination. The manuscript explains why the shared paths protect the comparisons and how the model matches the perturbation convention.

Both mathematical reviews checked the reset timing and the exact ties against the expanded graph. Earlier results include robust total reward and unperturbed reachability bounds. The theorem uses exact evaluation and a radius that decreases with the state count.

OpenAI Codex prepared the argument and formalization. OpenAI GPT-6.2 Sol reviewed the mathematical claims, primary sources and literature and prepared the editorial notes. The verification record identifies the released Lean source. The researchers cited here are responsible for their own work and have not been asked to endorse this submission. Human technical review is pending. We make no priority claim.
