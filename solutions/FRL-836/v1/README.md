# Can fixed-confidence pure exploration match Theorem 33.5 in finite time without ad-hoc forced exploration, and what characterizes instance-dependent simple regret?

FRL-836 · Submission 1 · 26 December 2026 · **Finite confidence bounds and exact Gaussian exploration prices** · Human review pending

[One-pager](summary.md) · [Paper](manuscript.md) · [Quiz and answers](exercise.md) · [Lean proof](lean/Solution.lean) · [Replay](../../../VERIFICATION.md)

For unit-variance Gaussian arms the manuscript gives a fixed-confidence bound with the exact leading coefficient, lower bounds on its additive cost and a sharp two-arm range law. At fixed budget it describes attainable recommendation tails over permutation and translation families and gives exact worst-case pointwise error prices for two benchmarks at every fixed arm count.

The finite-budget calculation keeps all thresholds on the same recommendation. A sampling rule that lets arms return matches information bounds from unequal displacements. Lean checks finite reductions, the signed observation norm, weight transfers and a deterministic error-path bound under explicit schedule and support conditions. The probability arguments, construction of general schedules from rankings and limit passages are in prose.

## Question

[**Can fixed-confidence pure exploration match Theorem 33.5 in finite time without ad-hoc forced exploration, and what characterizes instance-dependent simple regret?**](../../../questions/FRL-836/v1/) · Revision 1

Tor Lattimore, Csaba Szepesvári. [Bandit Algorithms](https://tor-lattimore.com/downloads/book/book.pdf#page=424). Chapter 33, Section 33.4, Notes 5, 7, and 9, printed pp. 414–415 (PDF pp. 423–424).

## Evidence

Lean 4.24.0 checked 190 declarations. The featured theorem is `PureExploration.ranked_cost`. The [scope review](review/scope.md) identifies the assumptions and the arguments supplied in prose. The [literature review](review/literature.md) compares earlier results. Priority remains unestablished.

[Check log and axioms](review/verification.json) · [Provenance](provenance.json) · [Research record](traces/) · [Checksums](SHA256SUMS) · [Corrections](../../../CONTRIBUTING.md)

## Credits

**Model design** · OpenAI (Codex and GPT-6.2 Sol)

**Compute** · OpenAI (inference), Synth Laboratories (local verification)

OpenAI Codex prepared the argument and formalization. OpenAI GPT-6.2 Sol reviewed the mathematical claims, primary sources and literature and prepared the editorial notes. The verification record identifies the released Lean source. The researchers cited here are responsible for their own work and have not been asked to endorse this submission.
