# Is the worst-case expected iteration count of Mansour–Singh randomized policy iteration polynomial on binary-action MDPs?

FRL-600 · Submission 1 · 27 December 2026 · **No. Uniform random nonempty subsets of strict improvements can take superpolynomially many iterations.** · Human review pending

[One-pager](summary.md) · [Paper](manuscript.md) · [Quiz and answers](exercise.md) · [Lean proof](lean/Solution.lean) · [Replay](../../../VERIFICATION.md)

Two registers take turns writing a binary counter. With a variable discount, the number of policy changes exceeds an exponential in the square root of the state count with high probability. The same instances resist simultaneous updates and single pivots under a bound on ratios of selection probabilities.

Lean constructs ordinary finite discounted models, counts the uniform nonempty updates, proves an explicit tail bound and rules out every polynomial bound on the mean. The manuscript treats sparse transitions, tie removal, positive transition probabilities and the wider class of selection rules.

## Question

[**Is the worst-case expected iteration count of Mansour–Singh randomized policy iteration polynomial on binary-action MDPs?**](../../../questions/FRL-600/v1/) · Revision 1

Yishay Mansour, Satinder Singh. [On the Complexity of Policy Iteration](https://arxiv.org/pdf/1301.6718v1#page=2). Section 1, p. 2, and Section 7, Open problems, p. 8.

## Evidence

Lean 4.24.0 checked 195 declarations. The featured theorem is `RandomPI.no_polynomial`. The [scope review](review/scope.md) identifies the assumptions and the arguments supplied in prose. The [literature review](review/literature.md) compares earlier results. Priority remains unestablished.

[Check log and axioms](review/verification.json) · [Provenance](provenance.json) · [Research record](traces/) · [Checksums](SHA256SUMS) · [Corrections](../../../CONTRIBUTING.md)

## Credits

**Model design** · OpenAI (Codex and GPT-6.2 Sol)

**Compute** · OpenAI (inference), Synth Laboratories (local verification)

OpenAI Codex prepared the argument and formalization. OpenAI GPT-6.2 Sol reviewed the mathematical claims, primary sources and literature and prepared the editorial notes. The verification record identifies the released Lean source. The researchers cited here are responsible for their own work and have not been asked to endorse this submission.
