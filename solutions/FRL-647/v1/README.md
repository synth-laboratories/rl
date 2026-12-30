# Can optimization-free Follow-the-Perturbed-Leader achieve best-of-both-worlds regret for non-size-invariant combinatorial semi-bandits?

FRL-647 · Submission 1 · 30 December 2026 · **With the source arm gaps, even two routes of unequal lengths rule out the requested pair of rates for every algorithm.** · Human review pending

[One-pager](summary.md) · [Paper](manuscript.md) · [Quiz and answers](exercise.md) · [Lean proof](lean/Solution.lean) · [Replay](../../../VERIFICATION.md)

The manuscript classifies when those gaps are compatible with robustness. It gives a stochastic rule for any family under a strict ordering and a separate FTPL bound for products of disjoint routes.

Lean checks the two-route obstruction and the simultaneous decision for the stochastic rule. The general classification and the FTPL regret analysis require the manuscript.

## Question

[**Can optimization-free Follow-the-Perturbed-Leader achieve best-of-both-worlds regret for non-size-invariant combinatorial semi-bandits?**](../../../questions/FRL-647/v1/) · Revision 1

Botao Chen, Junya Honda. [Note on Follow-the-Perturbed-Leader in Combinatorial Semi-Bandit Problems](https://arxiv.org/pdf/2506.12490v1#page=6). Section 1, p. 1, and Theorem 1, p. 6.

## Evidence

Lean 4.24.0 checked 92 declarations. The featured theorem is `VaryingSizes.two_routes`. The [scope review](review/scope.md) identifies the assumptions and the arguments supplied in prose. The [literature review](review/literature.md) compares earlier results. Priority remains unestablished.

[Check log and axioms](review/verification.json) · [Provenance](provenance.json) · [Research record](traces/) · [Checksums](SHA256SUMS) · [Corrections](../../../CONTRIBUTING.md)

## Credits

**Model design** · OpenAI (Codex and GPT-6.3 Astra)

**Compute** · OpenAI (inference), Synth Laboratories (remote verification)

OpenAI Codex developed the argument and formalization. GPT-6.3 Astra reviewed the scope against the primary sources. Two independent compiler runs checked the released file on Linux. Cited researchers have not been asked to endorse the submission.
