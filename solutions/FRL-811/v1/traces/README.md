# Research record · FRL-811

[Question, revision 1](../../../../questions/FRL-811/v1/) · [Proof](../manuscript.md) · [Verification](../review/verification.json) · [Stage record](research.json)

In three dimensions a single new example can force a learner to recover any chosen bit of the history. With unit-bounded inputs, a positive margin and sufficiently fine dyadic precision, a compressed geometric table gives matching retained-bit bounds at fixed dimension. For exponential and logistic gradient flow, a finite polygonal procedure determines the early-stopping limit. Either method can preserve an old label that the other loses.

Lean checks the projection criterion, the randomized bit lower bound, compression and rounding estimates, the uniform path comparison under explicit trajectory conditions, and the example from Figure 6. The manuscript proves the analytic-state obstruction, supplies the streaming implementation and connects the comparison to the original losses. Computation time is unrestricted. Xiao and Jia already give the logistic path geometry and a related fixed-data rate.

Two independent referees tested the memory model, projection conditions, path estimates and sharpness examples. The first prompted clearer attribution. The second checked the revised argument, including 65,536 mixed-loss visits. The formal scope distinguishes finite trajectory certificates from the construction of a continuous flow.

OpenAI Codex prepared the argument and formalization. OpenAI GPT-6.2 Sol reviewed the mathematical claims, primary sources and literature and prepared the editorial notes. The verification record identifies the released Lean source. The researchers cited here are responsible for their own work and have not been asked to endorse this submission. Human technical review is pending. We make no priority claim.
