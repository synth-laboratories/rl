# Research record · FRL-788

[Question, revision 1](../../../../questions/FRL-788/v1/) · [Proof](../manuscript.md) · [Verification](../review/verification.json) · [Stage record](research.json)

An input-dependent transition table tracks each regular language exactly at every length when configured for that language. With an unknown target, a learner sampling consistent tables has bounded expected cumulative regret. Recovering the language exactly can take exponentially many episodes.

Lean verifies the scan, the regret recursion with both kinds of feedback, the finite test criterion and the sharp distinguishing horizon. The manuscript supplies the source-dependent minimax rates and active query analysis. The learner can use exponential computation.

The reviews distinguish exact target-specific parameters from an impossible zero-error first episode for every unknown target. The original terminal reward reveals the label after either action. One-sided observations and word selection are separate exploration protocols.

OpenAI Codex prepared the argument and formalization. OpenAI GPT-6.2 Sol reviewed the mathematical claims, primary sources and literature and prepared the editorial notes. The verification record identifies the released Lean source. The researchers cited here are responsible for their own work and have not been asked to endorse this submission. Human technical review is pending. We make no priority claim.
