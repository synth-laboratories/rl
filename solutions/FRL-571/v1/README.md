# Does coverage of short histories make passive evaluation stable?

FRL-571 · Submission 1 · 23 December 2026 · **Lean checked** · Human review pending

[One-pager](summary.md) · [Paper](manuscript.md) · [Quiz and answers](exercise.md) · [Lean proof](lean/Solution.lean) · [Replay](../../../VERIFICATION.md)

No. Two reward models can be exponentially hard to distinguish in a log even when the logger covers every triple. The target policy earns at least 1/12 more in one model than the other.

Lean checks the binary experiment, coverage inequality, separation and testing cost. The manuscript maps state and reward histories into this experiment and derives the exact finite sample curve.

## Question

[**Does coverage of short histories make passive evaluation stable?**](../../../questions/FRL-571/v1/) · Revision 1

Jeongyeol Kwon, Shie Mannor, Constantine Caramanis, Yonathan Efroni. [RL in Latent MDPs is Tractable: Online Guarantees via Off-Policy Evaluation](https://proceedings.neurips.cc/paper_files/paper/2024/file/96bbdd0ed2a9e7cd2fb7caf2fae15f3d-Paper-Conference.pdf#page=10). Section 5, General OPE Lemma and Regret Guarantees for LMDPs, p. 10. Definition 4.1 and Lemma 4.2, pp. 7–8, give the comparison using segmented policies. (PDF p. 10).

## Evidence

The main declaration is `FrontierRL.Passive571.no_polynomial`. The [scope review](review/scope.md) compares the hypotheses and conclusions with the question. The [literature review](review/literature.md) gives earlier results and limits of the search. Priority remains unestablished.

[Check log and axioms](review/verification.json) · [Provenance](provenance.json) · [Research record](traces/) · [Checksums](SHA256SUMS) · [Corrections](../../../CONTRIBUTING.md)

## Credits

**Model design** · OpenAI (Codex, GPT-6.2 Sol)

**Compute** · OpenAI (inference), Synth Laboratories (local compute)

OpenAI Codex produced the argument, formalization and exposition. The precise solver variant and inference usage were unavailable. Separate GPT-6.2 Sol sessions checked scope, earlier work and exposition and replayed the Lean declarations. The listed researchers posed the underlying question. This submission makes no claim of their endorsement.
