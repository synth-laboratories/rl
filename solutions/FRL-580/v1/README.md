# How fast does averaged TD approach its limiting Gaussian law?

FRL-580 · Submission 1 · 23 December 2026 · **Lean checked** · Human review pending

[One-pager](summary.md) · [Paper](manuscript.md) · [Quiz and answers](exercise.md) · [Lean proof](lean/Solution.lean) · [Replay](../../../VERIFICATION.md)

**Sharp rate.** The Gaussian approximation error is of order T⁻¹⁄⁴ at step exponent 3/4. A shift from successive updates and a change in the approximating Gaussian’s covariance determine the leading constant. Balancing the two contributions comes within 8.9% of the optimum over fixed positive coefficients when both effects are present.

Lean checks the leading constant conditional on the expansion, the tuning inequality and example calculations. The Markov-chain expansion and rate proof are in the manuscript.

## Question

[**How fast does averaged TD approach its limiting Gaussian law?**](../../../questions/FRL-580/v1/) · Revision 1

Weichen Wu, Yuting Wei, Alessandro Rinaldo. [Uncertainty Quantification for Markov Chain Induced Martingales with Application to Temporal Difference Learning](https://arxiv.org/pdf/2502.13822v3#page=12). Section 4, p. 12, after Theorem 4.3 and before Eq. (25). The question also appears in v1 after Theorem 4. (PDF p. 12).

## Evidence

The main declaration is `FrontierRL.TDProfile.leading_limit`. The [scope review](review/scope.md) compares the hypotheses and conclusions with the question. The [literature review](review/literature.md) gives earlier results and limits of the search. Priority remains unestablished.

[Check log and axioms](review/verification.json) · [Provenance](provenance.json) · [Research record](traces/) · [Checksums](SHA256SUMS) · [Corrections](../../../CONTRIBUTING.md)

## Credits

**Model design** · OpenAI (Codex, GPT-6.2 Sol)

**Compute** · OpenAI (inference), Synth Laboratories (local compute)

OpenAI Codex produced the argument, formalization and exposition. The precise solver variant and inference usage were unavailable. Separate GPT-6.2 Sol sessions checked scope, earlier work and exposition and replayed the Lean declarations. The listed researchers posed the underlying question. This submission makes no claim of their endorsement.
