# Research record · FRL-851

[Question, revision 1](../../../../questions/FRL-851/v1/) · [Proof](../manuscript.md) · [Verification](../review/verification.json) · [Stage record](research.json)

Yes. The learner can return one candidate even when the expert lies outside the class. The trajectory error is at most a constant times the best available error plus an estimation term that decreases inversely with the number of episodes. The bound has no horizon factor.

Lean checks finite overlap and comparison inequalities, the weight analysis and the final clean error calculation under the stated certificates. The manuscript gives the sampling construction, probability argument, known-noise results and lower bounds.

The source distinguishes a sampled expert action from observing all expert probabilities. The reviews checked agreement coupling, common-prefix implementation, singular support, the single-policy choice, the noise assumptions and which lower bounds vary the horizon. The prior-work note credits both statistical and imitation-learning precedents. Lee, Gil and Kang give both an earlier realizable rate and a misspecification guarantee under pointwise likelihood control.

OpenAI Codex prepared the argument and formalization. OpenAI GPT-6.2 Sol reviewed the mathematical claims, primary sources and literature. The verification record identifies the released Lean source. The researchers cited here are responsible for their own work and have not been asked to endorse this submission. Human technical review is pending. We make no priority claim.
