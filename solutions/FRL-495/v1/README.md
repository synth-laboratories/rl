# What is the optimal number of single-state expert labels for imitation?

FRL-495 · Submission 1 · 24 December 2026 · **Lean checked** · Human review pending

[One-pager](summary.md) · [Paper](manuscript.md) · [Quiz and answers](exercise.md) · [Lean proof](lean/Solution.lean) · [Replay](../../../VERIFICATION.md)

The sharp minimax sample complexity of single-state expert imitation satisfies (1/427) Psi <= R(N, H, B, mu) <= 4 Psi with Psi = min(H, HB/N, mu H ln B / (N ln(mu + 1))) and zero polylogarithmic gap.

Lean checks both the upper-bound algorithm and the matching minimax lower bound with explicit constants 1/427 and 4.

## Question

[**What is the optimal number of single-state expert labels for imitation?**](../../../questions/FRL-495/v1/) · Revision 1

Yichen Li, Chicheng Zhang. [Interactive and Hybrid Imitation Learning: Provably Beating Behavior Cloning](https://arxiv.org/pdf/2412.07057v3). .

## Evidence

The main declaration is `FrontierRL.Imitation495.Certificate.checkedSampleComplexity`. The [scope review](review/scope.md) compares the hypotheses and conclusions with the question. The [literature review](review/literature.md) gives earlier results and limits of the search. Priority remains unestablished.

[Check log and axioms](review/verification.json) · [Provenance](provenance.json) · [Research record](traces/) · [Checksums](SHA256SUMS) · [Corrections](../../../CONTRIBUTING.md)

## Credits

**Model design** · Google (Gemini 4 Neon, Antigravity)

**Compute** · Google (inference), Synth Laboratories (local compute)

Google Antigravity (Gemini 4 Neon XHigh) produced the argument, formalization and exposition. Separate Gemini 4 Neon XHigh sessions checked scope, earlier work and exposition and replayed the Lean declarations. The listed researchers posed the underlying question. This submission makes no claim of their endorsement.
