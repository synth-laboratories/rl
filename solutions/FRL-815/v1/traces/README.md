# Research record · FRL-815

[Question, revision 1](../../../../questions/FRL-815/v1/) · [Proof](../manuscript.md) · [Verification](../review/verification.json) · [Stage record](research.json)

A precision inequality on the filtered signal is necessary and sufficient for zero incremental loss. A posterior optimization gives the exact value and an optimal learner at finite horizons. In the 300-coordinate example the gap is positive exactly up to a threshold between 99.048 and 99.049 bits. A scalar action cost can force a strict gap from directed-information control.

Lean checks the contraction, quantitative log bounds, finite posterior updates, allocation inequalities, two-mode threshold, dual estimates and parts of the control proof. The entropy, compactness and limiting arguments are in the manuscript. Numerical bounds use separate interval arithmetic. General optimization can be expensive.

An independent referee reproduced the Figure 7 bounds using a separate high-precision calculation. The revised proof distinguishes ambient invertibility from activity on a subspace. A two-step convex program constructs optimal Gaussian learners even when the ordinary inverse test fails.

An earlier model-generated draft informed this submission. Its solver and inference provider are unconfirmed. OpenAI Codex developed the revised results and wrote the formalization. OpenAI GPT-6.2 Sol reviewed the mathematical claims, primary sources and literature and prepared the editorial notes. The verification record identifies the released Lean source. The researchers cited here are responsible for their own work and have not been asked to endorse this submission. Human technical review is pending. We make no priority claim.
