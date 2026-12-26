# Research record · FRL-595

[Question, revision 1](../../../../questions/FRL-595/v1/) · [Proof](../manuscript.md) · [Verification](../review/verification.json) · [Stage record](research.json)

Waiting for returns to observed states yields an online off-policy TD learner with linear work and storage, a feature-independent approximation factor and mean-square error of order 1/t in the original stream. The guarantee uses finite conditional reward second moments. With arbitrary finite-mean rewards a single-law obstruction defeats the rate.

Lean checks the projected solution and approximation bound, finite sampling identities, estimates for averaging and the raw clock, and the coupled risk inequality. The manuscript connects these results through the Markov and martingale arguments and constructs the heavy-tailed law.

The independent review tested the sampling law, online storage, original stream clock and random waiting times. The final argument separates finite conditional second moments from arbitrary finite means and includes a single-law impossibility in the latter case.

OpenAI Codex prepared the argument and formalization. OpenAI GPT-6.2 Sol reviewed the mathematical claims, primary sources and literature and prepared the editorial notes. The verification record identifies the released Lean source. The researchers cited here are responsible for their own work and have not been asked to endorse this submission. Human technical review is pending. We make no priority claim.
