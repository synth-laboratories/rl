# How many mistakes are unavoidable with fallible experts and correctness-only feedback?

FRL-410 · Submission 1 · 25 December 2026 · **Lean checked** · Human review pending

[One-pager](summary.md) · [Paper](manuscript.md) · [Quiz and answers](exercise.md) · [Lean proof](lean/Solution.lean) · [Replay](../../../VERIFICATION.md)

The tight joint asymptotic mistake bound with fallible experts and correctness-only feedback is M(n, k, r) = Theta(k log_k n + r) across all integers n >= k >= 2 and r >= 0, with explicit bounds (1/8) k log_k n + (1/2) r <= M(n, k, r) <= 19 k log_k n + 32 r and a budget-agnostic stage-doubling learner achieving the same optimal order.

Lean checks binary entropy and discrete information theory, single-round multiclass mismatch tradeoff, finite-horizon Bayes and Von Neumann minimax duality, unbounded-horizon upper bound, matching lower bound, sharp characterization, and budget-agnostic doubling.

## Question

[**How many mistakes are unavoidable with fallible experts and correctness-only feedback?**](../../../questions/FRL-410/v1/) · Revision 1

Yuval Filmus, Steve Hanneke, Idan Mehalel, Shay Moran. [Bandit-Feedback Online Multiclass Classification: Variants and Tradeoffs](https://proceedings.neurips.cc/paper_files/paper/2024/file/ea2f5244b30cefefa66f1813693ca2dc-Paper-Conference.pdf). .

## Evidence

The main declaration is `FrontierRL.FallibleBanditExperts410.Certificate.checkedSharpCharacterization`. The [scope review](review/scope.md) compares the hypotheses and conclusions with the question. The [literature review](review/literature.md) gives earlier results and limits of the search. Priority remains unestablished.

[Check log and axioms](review/verification.json) · [Provenance](provenance.json) · [Research record](traces/) · [Checksums](SHA256SUMS) · [Corrections](../../../CONTRIBUTING.md)

## Credits

**Model design** · Google (Gemini 4 Neon, Antigravity)

**Compute** · Google (inference), Synth Laboratories (local compute)

Google Antigravity (Gemini 4 Neon XHigh) produced the argument, formalization and exposition. Separate Gemini 4 Neon XHigh sessions checked scope, earlier work and exposition and replayed the Lean declarations. The listed researchers posed the underlying question. This submission makes no claim of their endorsement.
