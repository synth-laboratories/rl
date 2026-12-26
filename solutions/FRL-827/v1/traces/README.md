# Research record · FRL-827

[Question, revision 1](../../../../questions/FRL-827/v1/) · [Proof](../manuscript.md) · [Verification](../review/verification.json) · [Stage record](research.json)

A shared policy can represent near-perfect answers to all prompts and still stop learning one of them permanently. For binary logits with a positive definite feature Gram matrix and nonpositive cross terms, an exact test classifies the possible outcomes. The two-prompt model gives a sharp rescue exponent. A three-prompt example separates per-prompt floors from the optimal aggregate pass-at-k tradeoff.

Lean checks the drift bound, path costs, optimal target comparison, all-budget counterexample, entropy bounds and a graph test for activation. The manuscript supplies the probabilistic arguments, including the almost-sure classification. The optimal entropy policy uses capped group updates, and the general network problem remains open.

Independent referees checked the interference threshold, the extension to all sign patterns and the variable-group rescue bounds. The second round compared 384 adaptive-control instances in exact arithmetic. The review distinguishes the aggregate frontier from the earlier prompt-floor program.

OpenAI Codex prepared the argument and formalization. OpenAI GPT-6.2 Sol reviewed the mathematical claims, primary sources and literature and prepared the editorial notes. The verification record identifies the released Lean source. The researchers cited here are responsible for their own work and have not been asked to endorse this submission. Human technical review is pending. We make no priority claim.
