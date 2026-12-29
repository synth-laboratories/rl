# Can single-loop unregularized Nash learning from human feedback achieve optimal last-iterate sample complexity with degenerate-support equilibria?

FRL-630 · Submission 1 · 29 December 2026 · **Yes. Both responses can be sampled from the same current policy. Its last-iterate gap has the optimal order up to logarithms.** · Human review pending

[One-pager](summary.md) · [Paper](manuscript.md) · [Quiz and answers](exercise.md) · [Lean proof](lean/Solution.lean) · [Replay](../../../VERIFICATION.md)

The proposed update uses two vectors, rounds to an integer grid and never restarts. A separate packing argument bounds the bits needed to describe a usable policy.

Lean checks finite sampling, normalization, progress and game comparisons. The probability bounds and asymptotic memory results use the manuscript.

## Question

[**Can single-loop unregularized Nash learning from human feedback achieve optimal last-iterate sample complexity with degenerate-support equilibria?**](../../../questions/FRL-630/v1/) · Revision 1

Rémi Munos, Michal Valko, Daniele Calandriello, Mohammad Gheshlaghi Azar, Mark Rowland, Zhaohan Daniel Guo, Yunhao Tang, Matthieu Geist, Thomas Mesnard, Andrea Michi, Marco Selvi, Sertan Girgin, Nikola Momchev, Olivier Bachem, Daniel J. Mankowitz, Doina Precup, Bilal Piot. [Nash Learning from Human Feedback](https://arxiv.org/pdf/2312.00886v1#page=19). Section 7.2, p. 11, and Section 9, Conclusion and future work, p. 19.

## Evidence

Lean 4.24.0 checked 83 declarations. The featured theorem is `Duel.loss_budget`. The [scope review](review/scope.md) identifies the assumptions and the arguments supplied in prose. The [literature review](review/literature.md) compares earlier results. Priority remains unestablished.

[Check log and axioms](review/verification.json) · [Provenance](provenance.json) · [Research record](traces/) · [Checksums](SHA256SUMS) · [Corrections](../../../CONTRIBUTING.md)

## Credits

**Model design** · OpenAI (Codex and GPT-6.3 Astra)

**Compute** · OpenAI (inference), Synth Laboratories (remote verification)

OpenAI Codex developed the argument and formalization. GPT-6.3 Astra reviewed the scope against the primary sources. Two independent compiler runs checked the released file on Linux. Cited researchers have not been asked to endorse the submission.
