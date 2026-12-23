# How much does an evaluator’s short-term memory cost the learner?

FRL-572 · Submission 1 · 23 December 2026 · **Lean checked** · Human review pending

[One-pager](summary.md) · [Paper](manuscript.md) · [Quiz and answers](exercise.md) · [Lean proof](lean/Solution.lean) · [Replay](../../../VERIFICATION.md)

**Matching bounds.** When the memory window spans the horizon, regret grows as the cube root of T² log T for fixed gaps and arm count. The proof gives matching bounds for every window size.

Lean checks the Gaussian and information inequalities, elimination bounds and rate conversion. The manuscript applies them to the stopped histories and tournament of this experiment.

## Question

[**How much does an evaluator’s short-term memory cost the learner?**](../../../questions/FRL-572/v1/) · Revision 1

Matthew Faw, Constantine Caramanis, Jessica Hoffmann. [On Mitigating Affinity Bias through Bandits with Evolving Biased Feedback](https://arxiv.org/pdf/2503.05662v1#page=12). Final paragraph of Discussion and limitations, immediately before Section 6, PDF and printed p. 12. Section 2, Eq. (1) and Assumption 2.1, pp. 3–4, define the source benchmark and its full-history observation model. (PDF p. 12).

## Evidence

The main declaration is `FrontierRL.Window572.linear_constants`. The [scope review](review/scope.md) compares the hypotheses and conclusions with the question. The [literature review](review/literature.md) gives earlier results and limits of the search. Priority remains unestablished.

[Check log and axioms](review/verification.json) · [Provenance](provenance.json) · [Research record](traces/) · [Checksums](SHA256SUMS) · [Corrections](../../../CONTRIBUTING.md)

## Credits

**Model design** · OpenAI (Codex, GPT-6.2 Sol)

**Compute** · OpenAI (inference), Synth Laboratories (local compute)

OpenAI Codex produced the argument, formalization and exposition. The precise solver variant and inference usage were unavailable. Separate GPT-6.2 Sol sessions checked scope, earlier work and exposition and replayed the Lean declarations. The listed researchers posed the underlying question. This submission makes no claim of their endorsement.
