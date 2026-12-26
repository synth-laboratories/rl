# Can adaptive sampling universally beat equal allocation with three or more Bernoulli arms?

FRL-314 · Submission 1 · 26 December 2026 · **Two batches beat equal allocation on every Bernoulli instance with at least three arms** · Human review pending

[One-pager](summary.md) · [Paper](manuscript.md) · [Quiz and answers](exercise.md) · [Lean proof](lean/Solution.lean) · [Replay](../../../VERIFICATION.md)

Use an equal pilot, shorten one arm according to the second-largest pilot count, then compare all empirical means. The error exponent strictly improves at every unique-best instance. On [δ, 1−δ] the relative improvement is at least δ/[8(K−1)]. No positive percentage holds over the full open interval. The worst-case price against an oracle that chooses static weights is exactly K.

Lean proves strict improvement, the compact-interval guarantee and the Bernoulli price with a randomized rule represented by its probabilities on observed prefixes. The comparison concerns asymptotic exponents. A particular finite budget can favor equal allocation. The manuscript proves the allocation-menu threshold and the general exponential-family results.

## Question

[**Can adaptive sampling universally beat equal allocation with three or more Bernoulli arms?**](../../../questions/FRL-314/v1/) · Revision 1

Po-An Wang, Kaito Ariu, Alexandre Proutiere. [On Universally Optimal Algorithms for A/B Testing](https://raw.githubusercontent.com/mlresearch/v235/main/assets/wang24c/wang24c.pdf#page=2). Introduction, Open problem 1 and contribution (c).

## Evidence

Lean 4.24.0 checked 154 declarations. The featured theorem is `EqualPilot.strict_gain`. The [scope review](review/scope.md) identifies the assumptions and the arguments supplied in prose. The [literature review](review/literature.md) compares earlier results. Priority remains unestablished.

[Check log and axioms](review/verification.json) · [Provenance](provenance.json) · [Research record](traces/) · [Checksums](SHA256SUMS) · [Corrections](../../../CONTRIBUTING.md)

## Credits

**Model design** · OpenAI (Codex and GPT-6.2 Sol)

**Compute** · OpenAI (inference), Synth Laboratories (local verification)

OpenAI Codex prepared the argument and formalization. OpenAI GPT-6.2 Sol reviewed the mathematical claims, primary sources and literature and prepared the editorial notes. The verification record identifies the released Lean source. The researchers cited here are responsible for their own work and have not been asked to endorse this submission.
