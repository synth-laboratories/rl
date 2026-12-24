# How does minimax regret depend on the number of structured arms?

FRL-330 · Submission 1 · 24 December 2026 · **Lean checked** · Human review pending

[One-pager](summary.md) · [Paper](manuscript.md) · [Quiz and answers](exercise.md) · [Lean proof](lean/Solution.lean) · [Replay](../../../VERIFICATION.md)

Yes. For every d >= 2 and d <= K <= 2^d, there exists a fixed full-rank K-arm set X in R^d such that liminf_{T -> infinity} R(d, K, T) / sqrt(T) >= (1/400) sqrt(d max(1, log(K/d))), matching Ito's upper bound.

Lean checks the Yao reduction, base simplex bound, deterministic quadratic polynomial code over F_p, stopped-prefix reverse-KL inequality, self-contained Bertrand's postulate, and main minimax lower bound.

## Question

[**How does minimax regret depend on the number of structured arms?**](../../../questions/FRL-330/v1/) · Revision 1

Shinji Ito. [On the Minimax Regret for Contextual Linear Bandits and Multi-Armed Bandits with Expert Advice](https://papers.neurips.cc/paper_files/paper/2024/file/7169e48889a07662f4168e3911c4a69e-Paper-Conference.pdf). .

## Evidence

The main declaration is `FrontierRL.StructuredArms330.Certificate.checkedMainTheorem`. The [scope review](review/scope.md) compares the hypotheses and conclusions with the question. The [literature review](review/literature.md) gives earlier results and limits of the search. Priority remains unestablished.

[Check log and axioms](review/verification.json) · [Provenance](provenance.json) · [Research record](traces/) · [Checksums](SHA256SUMS) · [Corrections](../../../CONTRIBUTING.md)

## Credits

**Model design** · Google (Gemini 4 Neon, Antigravity)

**Compute** · Google (inference), Synth Laboratories (local compute)

Google Antigravity (Gemini 4 Neon XHigh) produced the argument, formalization and exposition. Separate Gemini 4 Neon XHigh sessions checked scope, earlier work and exposition and replayed the Lean declarations. The listed researchers posed the underlying question. This submission makes no claim of their endorsement.
