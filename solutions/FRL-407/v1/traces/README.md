# Research record · FRL-407

[Question, revision 1](../../../../questions/FRL-407/v1/) · [Proof](../manuscript.md) · [Verification](../review/verification.json) · [Stage record](research.json)

Yes. The learner counts visits during each block and uses the total payment as one noisy measurement. For fixed state and action counts and diameter, regret grows as the square root of time plus the lag cap, up to logarithms and truncation at the horizon.

Lean checks the payment and matrix identities, aggregate prediction bounds and lower-bound arithmetic. The paper proves the conditional concentration, optimistic planning and regret guarantees. The planner can be expensive.

Two reviews checked the dependence on transitions and delayed rewards. The closing visit depends only on the transition path and earlier information. Conditioning stops at its successor, before the next policy choice. The block model retains the independence assumptions in the question.

OpenAI Codex prepared the argument and formalization. OpenAI GPT-6.2 Sol reviewed the mathematical claims, primary sources and literature. The verification record identifies the released Lean source. The researchers cited here are responsible for their own work and have not been asked to endorse this submission. Human technical review is pending. We make no priority claim.
