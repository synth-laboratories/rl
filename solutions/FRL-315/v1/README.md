# Can a fixed-budget best-arm learner match its optimal rate uniformly across instances?

FRL-315 · Submission 1 · 27 December 2026 · **The two rates equal 7/64 at three arms and have the same leading constant as the number of arms grows.** · Human review pending

[One-pager](summary.md) · [Paper](manuscript.md) · [Quiz and answers](exercise.md) · [Lean proof](lean/Solution.lean) · [Replay](../../../VERIFICATION.md)

One Gaussian rule gives a uniform error bound at three arms, even when the probability of success is small. With a fixed number of batches, the two orders of limits give different powers of the number of arms starting at three batches.

Lean checks the sampling rule on arbitrary score paths, a two-batch obstruction, and parts of the rank, survival and hidden-label arguments. The Gaussian probability bounds and the passage to the asymptotic rates use the manuscript. Exact unrestricted equality for each fixed number of arms above three remains open.

## Question

[**Can a fixed-budget best-arm learner match its optimal rate uniformly across instances?**](../../../questions/FRL-315/v1/) · Revision 1

Junpei Komiyama, Taira Tsuchiya, Junya Honda. [Minimax Optimal Algorithms for Fixed-Budget Best Arm Identification](https://proceedings.neurips.cc/paper_files/paper/2022/file/43c18853329c7504996b255252b6cb1f-Paper-Conference.pdf#page=10). Section 5, fourth discussion item (interchange of the worst case and sample-size limit).

## Evidence

Lean 4.24.0 checked 105 declarations. The featured theorem is `UniformRate.capped_pairs`. The [scope review](review/scope.md) identifies the assumptions and the arguments supplied in prose. The [literature review](review/literature.md) compares earlier results. Priority remains unestablished.

[Check log and axioms](review/verification.json) · [Provenance](provenance.json) · [Research record](traces/) · [Checksums](SHA256SUMS) · [Corrections](../../../CONTRIBUTING.md)

## Credits

**Model design** · OpenAI (Codex and GPT-6.2 Sol)

**Compute** · OpenAI (inference), Synth Laboratories (local verification)

OpenAI Codex prepared the argument and formalization. OpenAI GPT-6.2 Sol reviewed the mathematical claims, primary sources and literature and prepared the editorial notes. The verification record identifies the released Lean source. The researchers cited here are responsible for their own work and have not been asked to endorse this submission.
