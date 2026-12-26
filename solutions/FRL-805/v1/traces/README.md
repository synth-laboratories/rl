# Research record · FRL-805

[Question, revision 1](../../../../questions/FRL-805/v1/) · [Proof](../manuscript.md) · [Verification](../review/verification.json) · [Stage record](research.json)

A uniform trajectory bound yields convergence of sampled SGD for shared logits with a full-row-rank feature path. Finite interpolation tests detect rigidity on arbitrary closed convex constraints. A convex program learns a mixture of candidate transformations under a bound on task distortion.

Lean checks the finite-direction path bound, sampled steps and selected gradient, interpolation, transformation and geometric inequalities. The analytic network, convex extension and minimax arguments are in the manuscript. The results do not identify the true map or cover arbitrary neural networks.

The first review separated uniform control of Hessians from the paper's topology on generator values and gradients. The revised argument gives a criterion for each and a five-prompt example distinguishing them. The second review checked the sampled-label extension and the finite-jet construction as data points merge.

An earlier model-generated draft informed this submission. Its solver and inference provider are unconfirmed. OpenAI Codex developed the revised results and wrote the formalization. OpenAI GPT-6.2 Sol reviewed the mathematical claims, primary sources and literature and prepared the editorial notes. The verification record identifies the released Lean source. The researchers cited here are responsible for their own work and have not been asked to endorse this submission. Human technical review is pending. We make no priority claim.
