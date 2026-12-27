# Research record · FRL-776

[Question, revision 1](../../../../questions/FRL-776/v1/) · [Proof](../manuscript.md) · [Verification](../review/verification.json) · [Stage record](research.json)

The manuscript matches regret and query rates at fixed fractions below full querying, gives the balanced power 2n/(2n+1) at fixed positive parameters, and characterizes every budget by finite optimization and a limit. It treats additive distance errors, offline examples and specific advice and warning models.

Lean proves finite regret and query duality, the posterior information bound, witness and conditional-cost estimates, clock coupling and rate inequalities, and the balanced root calculation. The full learning experiments, VC cover, compactness of the strategy distributions and infinite-state reduction use manuscript arguments.

The second referee caught a false shortcut at zero transition smoothness. The corrected rule requires a witness from the actual mentor. The rate assumes a known dominating law, unobserved rewards and a stated geometric scale. Near full querying the exact variational formula need not be fast.

OpenAI Codex prepared the argument and formalization. OpenAI GPT-6.2 Sol reviewed the mathematical claims, primary sources and literature and prepared the editorial notes. The verification record identifies the released Lean source. The researchers cited here are responsible for their own work and have not been asked to endorse this submission. Human technical review is pending. We make no priority claim.
