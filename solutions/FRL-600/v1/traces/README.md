# Research record · FRL-600

[Question, revision 1](../../../../questions/FRL-600/v1/) · [Proof](../manuscript.md) · [Verification](../review/verification.json) · [Stage record](research.json)

Two registers take turns writing a binary counter. With a variable discount, the number of policy changes exceeds an exponential in the square root of the state count with high probability. The same instances resist simultaneous updates and single pivots under a bound on ratios of selection probabilities.

Lean constructs ordinary finite discounted models, counts the uniform nonempty updates, proves an explicit tail bound and rules out every polynomial bound on the mean. The manuscript treats sparse transitions, tie removal, positive transition probabilities and the wider class of selection rules.

Earlier work gives substantial precedent for the negative answer, including Friedmann’s Switch-Half theorem. The independent reviews checked arbitrary partial switches, stochastic rows and the deletion of idle ticks. The original upper bound is exponential with a reduced exponent.

OpenAI Codex prepared the argument and formalization. OpenAI GPT-6.2 Sol reviewed the mathematical claims, primary sources and literature and prepared the editorial notes. The verification record identifies the released Lean source. The researchers cited here are responsible for their own work and have not been asked to endorse this submission. Human technical review is pending. We make no priority claim.
