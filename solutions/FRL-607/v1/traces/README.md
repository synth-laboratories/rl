# Research record · FRL-607

[Question, revision 1](../../../../questions/FRL-607/v1/) · [Proof](../manuscript.md) · [Verification](../review/verification.json) · [Stage record](research.json)

Every nondegenerate locally observable game admits regret at most 64 m √(kn log k). A family with shared outcomes forces the product of m and √(kn), up to the horizon cap. With a fixed number of outcomes a different learner removes all dependence on the number of actions.

Lean checks the upper bound and a finite lower family with exponentially many outcomes. The manuscript extends the lower bound up to logarithms to polynomially many outcomes and proves the fixed-outcome result. The exact joint rate at intermediate sizes and the remaining logarithms stay open.

Both mathematical reviews checked boundary ties, the endpoint probabilities of the feedback chains and the visibility of neighboring comparisons. The comparison with earlier work distinguishes linear observers with a free conditioning parameter from games with a finite outcome count.

OpenAI Codex prepared the argument and formalization. OpenAI GPT-6.2 Sol reviewed the mathematical claims, primary sources and literature and prepared the editorial notes. The verification record identifies the released Lean source. The researchers cited here are responsible for their own work and have not been asked to endorse this submission. Human technical review is pending. We make no priority claim.
