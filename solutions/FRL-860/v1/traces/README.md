# Research record · FRL-860

[Question, revision 1](../../../../questions/FRL-860/v1/) · [Proof](../manuscript.md) · [Verification](../review/verification.json) · [Stage record](research.json)

Yes. A planner satisfying only the average-gain condition can incur linear regret even with immediate feedback. Under statewise extended value iteration with confidence input 1/T, the worst-case expected regret has order √(T log T) for fixed parameters and at least two actions.

Lean checks finite excursion and credit identities, score comparisons, normalized gain inequalities, geometric leakage and conditions for an empty bounded interval. The stochastic process, planner interpretation, rates and lower-bound trajectories require review of the manuscript.

The review separates a permissible planner from the statewise value iteration, a fixed trap from varying gaps, and empty bounded confidence sets from well-defined regret. It also distinguishes stationary reward totals from stationary timing vectors. The proposed correct-input counterexample depends on this last distinction. The related-work note credits Kalvit and Zeevi for the moderate-gap UCB mechanism.

OpenAI Codex prepared the argument and formalization. OpenAI GPT-6.2 Sol reviewed the mathematical claims, primary sources and literature. The verification record identifies the released Lean source. The researchers cited here are responsible for their own work and have not been asked to endorse this submission. Human technical review is pending. We make no priority claim.
