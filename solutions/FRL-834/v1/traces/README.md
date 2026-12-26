# Research record · FRL-834

[Question, revision 1](../../../../questions/FRL-834/v1/) · [Proof](../manuscript.md) · [Verification](../review/verification.json) · [Stage record](research.json)

The best asymptotic loss at precommitted streaming least-squares queries costs a square-root condition factor over a separate estimate. With no curvature floor the sharp uniform anytime rates are t^(−2/3) for excess loss and t^(−4/5) for squared gradient on quadratics under their respective noise bounds. A variational formula gives the leading scalar-coefficient constant.

Lean checks a finite noisy and noiseless query lower bound, energy and coefficient identities, determinant inequalities and selected rate estimates. The stochastic limits, variational formula and sharp constants use manuscript arguments. The streaming theorem uses a fourth-moment envelope. The general smooth nonlinear question remains open.

Two independent referees checked the lower bounds and the sharp scalar optimization separately. The revised argument handles randomized arrays without integrability at early queries and keeps the fixed-law lower bound distinct from the uniform polynomial rates.

An earlier model-generated draft informed this submission. Its solver and inference provider are unconfirmed. OpenAI Codex developed the revised results and wrote the formalization. OpenAI GPT-6.2 Sol reviewed the mathematical claims, primary sources and literature and prepared the editorial notes. The verification record identifies the released Lean source. The researchers cited here are responsible for their own work and have not been asked to endorse this submission. Human technical review is pending. We make no priority claim.
