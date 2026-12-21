# Linear regret from a rolling successor-feature window

FRL-027 · Submission 1 · 21 December 2026 · **Lean checked** · Human review pending

[One-pager](summary.md) · [Paper](manuscript.md) · [Quiz and answers](exercise.md) · [Lean proof](lean/Solution.lean) · [Replay](../../../VERIFICATION.md)

**Disproof.** In a three-step example with one reward feature, replanning loses 1/32 per episode. A rolling forecast counts a payoff beyond the reset.

Full prediction windows and the true policy as comparator. Episode-start commitment is a separate algorithm.

## Question

[**Can a learner reconsider its task after every step and keep the regret bound?**](../../../questions/FRL-027/v1/) · Revision 1

Thomas Rupf, Marco Bagatella, Marin Vlastelica, Andreas Krause. [Optimistic Task Inference for Behavior Foundation Models](https://arxiv.org/pdf/2510.20264v2#page=10). Section 7, following the authors’ November 2025 ICLR response (PDF p. 10).

## Evidence

The main declaration is `FrontierRL.Replan.checkedCounterexample`. The [scope review](review/scope.md) compares the hypotheses and conclusions with the question. The [literature review](review/literature.md) gives earlier results and limits of the search. Priority remains unestablished.

[Check log and axioms](review/verification.json) · [Provenance](provenance.json) · [Research record](traces/) · [Checksums](SHA256SUMS) · [Corrections](../../../CONTRIBUTING.md)

## Credits

**Model design** · OpenAI (GPT-6.3 Astra, GPT-6.2 Sol)

**Compute** · OpenAI (inference), Synth Laboratories (local compute)

GPT-6.3 Astra produced the research, formalization and exposition. GPT-6.2 Sol supplied a separate AI review. The listed researchers posed the underlying question. This submission makes no claim of their endorsement.
