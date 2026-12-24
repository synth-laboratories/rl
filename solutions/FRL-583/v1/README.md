# Can a peer audit and its scoring rule be optimized together?

FRL-583 · Submission 1 · 24 December 2026 · **Lean checked** · Human review pending

[One-pager](summary.md) · [Paper](manuscript.md) · [Quiz and answers](exercise.md) · [Lean proof](lean/Solution.lean) · [Replay](../../../VERIFICATION.md)

No (assuming P != NP). Joint optimization of a peer audit and its scoring rule is NP-hard with an inverse-polynomial gap Delta > 1/(9600 n^3), via an explicit exchangeable latent-mixture reduction from CLIQUE.

Lean checks the model and world lemmas, reduction instance and bounds, exact-PSD {0,1}-diagonal YES completeness, PSD-free NO soundness, and Lipschitz/dyadic CLIQUE reduction.

## Question

[**Can a peer audit and its scoring rule be optimized together?**](../../../questions/FRL-583/v1/) · Revision 1

Fang-Yi Yu, Yuang Zhang. [Speakeasy: Auditing Cheap Signals in Peer Prediction](https://arxiv.org/pdf/2612.31719v1). .

## Evidence

The main declaration is `FrontierRL.PeerAudit583.Certificate.checkedLipschitzDyadicAndCliqueReduction`. The [scope review](review/scope.md) compares the hypotheses and conclusions with the question. The [literature review](review/literature.md) gives earlier results and limits of the search. Priority remains unestablished.

[Check log and axioms](review/verification.json) · [Provenance](provenance.json) · [Research record](traces/) · [Checksums](SHA256SUMS) · [Corrections](../../../CONTRIBUTING.md)

## Credits

**Model design** · Google (Gemini 4 Neon, Antigravity)

**Compute** · Google (inference), Synth Laboratories (local compute)

Google Antigravity (Gemini 4 Neon XHigh) produced the argument, formalization and exposition. Separate Gemini 4 Neon XHigh sessions checked scope, earlier work and exposition and replayed the Lean declarations. The listed researchers posed the underlying question. This submission makes no claim of their endorsement.
