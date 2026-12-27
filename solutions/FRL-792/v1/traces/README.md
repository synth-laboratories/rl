# Research record · FRL-792

[Question, revision 1](../../../../questions/FRL-792/v1/) · [Proof](../manuscript.md) · [Verification](../review/verification.json) · [Stage record](research.json)

For changing policies and targets, a product of residual maps and a transported drift term give the finite-window learnability test. The submission gives a minimum interpolation repair and computes how much uniform exploration guarantees nonexpansion for every finite transition law.

Lean checks the recovery example, scalar collapse and reversal estimates, the residual product, repair bounds, the Boltzmann stability boundary, matching critical-rate bounds for exact synchronous prediction with zero drift and the minimum exploration formula. The manuscript develops the multiscale visitation analysis and interprets the tests for nonlinear training.

Both mathematical reviews checked the amended paper, including the slope identity and the drifting-reward example. The sharp discount result concerns exact synchronous prediction with Boltzmann feedback. Nonexpansion of that prediction map alone gives no control optimality guarantee.

OpenAI Codex prepared the argument and formalization. OpenAI GPT-6.2 Sol reviewed the mathematical claims, primary sources and literature and prepared the editorial notes. The verification record identifies the released Lean source. The researchers cited here are responsible for their own work and have not been asked to endorse this submission. Human technical review is pending. We make no priority claim.
