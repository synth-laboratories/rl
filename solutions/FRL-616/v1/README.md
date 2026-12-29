# Can online self-play learn a Markovian Nash equilibrium in zero-sum Markov games with Õ(H³ S (A+B)/ε²) episodes?

FRL-616 · Submission 1 · 29 December 2026 · **Two batches suffice on each fixed game above an instance-dependent threshold. Every fixed batch count can still pay the full action product in the worst case.** · Human review pending

[One-pager](summary.md) · [Paper](manuscript.md) · [Quiz and answers](exercise.md) · [Lean proof](lean/Solution.lean) · [Replay](../../../VERIFICATION.md)

An alternating sequence of hidden rows and columns forces many changes of experimental plan. On a fixed game, a preliminary estimate and two simultaneous response experiments give the desired leading rate. The uniform question with unrestricted adaptation remains open.

Lean checks the path values, a binary experiment bound at a given squared discrepancy, a symmetry calculation for hidden entries and a correction inequality. The game reduction and the full upper bound are in prose.

## Question

[**Can online self-play learn a Markovian Nash equilibrium in zero-sum Markov games with Õ(H³ S (A+B)/ε²) episodes?**](../../../questions/FRL-616/v1/) · Revision 1

Songtao Feng, Ming Yin, Yu-Xiang Wang, Jing Yang, Yingbin Liang. [Improving Sample Efficiency of Model-Free Algorithms for Zero-Sum Markov Games](https://arxiv.org/pdf/2308.08858v2#page=2). Section 1, p. 2.

## Evidence

Lean 4.24.0 checked 62 declarations. The featured theorem is `BatchPath.hidden_path`. The [scope review](review/scope.md) identifies the assumptions and the arguments supplied in prose. The [literature review](review/literature.md) compares earlier results. Priority remains unestablished.

[Check log and axioms](review/verification.json) · [Provenance](provenance.json) · [Research record](traces/) · [Checksums](SHA256SUMS) · [Corrections](../../../CONTRIBUTING.md)

## Credits

**Model design** · OpenAI (Codex and GPT-6.3 Astra)

**Compute** · OpenAI (inference), Synth Laboratories (remote verification)

OpenAI Codex developed the argument and formalization. GPT-6.3 Astra reviewed the scope against the primary sources. Two independent compiler runs checked the released file on Linux. Cited researchers have not been asked to endorse the submission.
