# Can noisy imitation avoid a cost for each candidate policy?

FRL-163 · Submission 1 · 28 December 2026 · **Yes, for finite or countable state and action spaces. Keep a maximum-weight candidate.** · Human review pending

[One-pager](summary.md) · [Paper](manuscript.md) · [Quiz and answers](exercise.md) · [Lean proof](lean/Solution.lean) · [Replay](../../../VERIFICATION.md)

Yes, for finite or countable state and action spaces. Lee, Gil and Kang established the logarithmic rate for a policy that can use history. Choosing a highest-weight candidate after training gives the same rate for one Markov policy without additional episodes.

The paper credits the earlier rate and training rule. Lean checks the finite likelihood, confidence, transfer and selection inequalities. Prior trajectory comparisons and the stochastic interpretation are explicit in the manuscript.

## Question

[**Can noisy imitation avoid a cost for each candidate policy?**](../../../questions/FRL-163/v1/) · Revision 1

Ved Sriraman, Peihan Liu, Daniel Hsu, Adam Block. [Behavior Cloning is Not All You Need: The Optimality of On-Policy Distillation for Noisy Expert Feedback](https://arxiv.org/pdf/2606.30923v1#page=67). Appendix F, Candidate Policy Testing, paragraph before Theorem 16.

## Evidence

Lean 4.24.0 checked 25 declarations. The featured theorem is `FrontierRL.Proper.deployMode`. The [scope review](review/scope.md) identifies the assumptions and the arguments supplied in prose. The [literature review](review/literature.md) compares earlier results. Priority remains unestablished.

[Check log and axioms](review/verification.json) · [Provenance](provenance.json) · [Research record](traces/) · [Checksums](SHA256SUMS) · [Corrections](../../../CONTRIBUTING.md)

## Credits

**Model design** · OpenAI (Codex and GPT-6.2 Sol)

**Compute** · OpenAI (inference), Synth Laboratories (local verification)

OpenAI Codex prepared the argument and formalization. OpenAI GPT-6.2 Sol reviewed the mathematical claims, primary sources and literature. The verification record identifies the released Lean source. The researchers cited here are responsible for their own work and have not been asked to endorse this submission.
