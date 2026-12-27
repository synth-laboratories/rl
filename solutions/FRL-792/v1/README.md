# What stochastic gradient dynamics drive Hessian spectral collapse across continual tasks, and how do they generalize to non-symmetric bootstrapped RL semi-gradients?

FRL-792 · Submission 1 · 27 December 2026 · **A fast Hessian direction can return on every SGD path. For Boltzmann expected backups, a sharp discount threshold separates global stability from possible nonuniqueness. At the threshold, residuals can decay as slowly as one over the square root of the update count.** · Human review pending

[One-pager](summary.md) · [Paper](manuscript.md) · [Quiz and answers](exercise.md) · [Lean proof](lean/Solution.lean) · [Replay](../../../VERIFICATION.md)

For changing policies and targets, a product of residual maps and a transported drift term give the finite-window learnability test. The submission gives a minimum interpolation repair and computes how much uniform exploration guarantees nonexpansion for every finite transition law.

Lean checks the recovery example, scalar collapse and reversal estimates, the residual product, repair bounds, the Boltzmann stability boundary, matching critical-rate bounds for exact synchronous prediction with zero drift and the minimum exploration formula. The manuscript develops the multiscale visitation analysis and interprets the tests for nonlinear training.

## Question

[**What stochastic gradient dynamics drive Hessian spectral collapse across continual tasks, and how do they generalize to non-symmetric bootstrapped RL semi-gradients?**](../../../questions/FRL-792/v1/) · Revision 1

Arjun Prakash, Naicheng He, Kaicheng Guo, Saket Tiwari, Tyrone Serapio, Ruo Yu Tao, Amy Greenwald, George Konidaris. [Spectral Collapse Drives Loss of Plasticity in Deep Continual Learning](https://arxiv.org/pdf/2509.22335v3#page=9). Sections 8–9, p. 9, Lemmas 4.6–4.7, p. 5, and Section 6, pp. 6–8.

## Evidence

Lean 4.24.0 checked 139 declarations. The featured theorem is `Collapse.feedback_boundary`. The [scope review](review/scope.md) identifies the assumptions and the arguments supplied in prose. The [literature review](review/literature.md) compares earlier results. Priority remains unestablished.

[Check log and axioms](review/verification.json) · [Provenance](provenance.json) · [Research record](traces/) · [Checksums](SHA256SUMS) · [Corrections](../../../CONTRIBUTING.md)

## Credits

**Model design** · OpenAI (Codex and GPT-6.2 Sol)

**Compute** · OpenAI (inference), Synth Laboratories (local verification)

OpenAI Codex prepared the argument and formalization. OpenAI GPT-6.2 Sol reviewed the mathematical claims, primary sources and literature and prepared the editorial notes. The verification record identifies the released Lean source. The researchers cited here are responsible for their own work and have not been asked to endorse this submission.
