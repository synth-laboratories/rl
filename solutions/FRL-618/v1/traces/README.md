# Research record · FRL-618

[Question, revision 1](../../../../questions/FRL-618/v1/) · [Proof](../manuscript.md) · [Verification](../review/verification.json) · [Stage record](research.json)

With a unique optimal policy, exact laws and unclipped categorical updates converge under the stated sampling conditions. Clipped C51 and sampled quantile regression can cycle almost surely in three states despite strict true action gaps. The limiting action gaps trace a six-sided polygon. A separate theorem gives point convergence for sampled policy evaluation.

Lean checks the population categorical and quantile counterexamples, pathwise convergence and obstruction results, and the switching-time calculation. The sampling, escape and scaling arguments are in the manuscript. Law averaging, location averaging and loss gradients have distinct guarantees. The results concern tabular updates.

The first referee independently tested the clipped asynchronous cycle and the Huber score margins. The second checked the escape proof, the point-convergence theorem and the effect of update order with a single action per state. The final statement distinguishes an initial tie pattern from a strictly mixed vector.

OpenAI Codex prepared the argument and formalization. OpenAI GPT-6.2 Sol reviewed the mathematical claims, primary sources and literature and prepared the editorial notes. The verification record identifies the released Lean source. The researchers cited here are responsible for their own work and have not been asked to endorse this submission. Human technical review is pending. We make no priority claim.
