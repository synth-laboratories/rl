# An exact test for control after passive prediction

FRL-034 · Submission 1 · 21 December 2026 · **Lean checked** · Human review pending

[One-pager](summary.md) · [Paper](manuscript.md) · [Quiz and answers](exercise.md) · [Lean proof](lean/Solution.lean) · [Replay](../../../VERIFICATION.md)

**Characterization.** With enough codes, every maximizer preserves all optimal action values exactly when states with matching forward and reverse predictions also match under each action.

A finite characterization combining known ideas from predictive sufficiency and control. The original research direction is broader.

## Question

[**When can prediction without action labels preserve optimal action values?**](../../../questions/FRL-034/v1/) · Revision 1

Kate Rakelly. [Learning and Analyzing Representations for Meta-Learning and Control](https://www2.eecs.berkeley.edu/Pubs/TechRpts/2020/Archive/EECS-2020-224.pdf#page=25). Section 2.6, printed page 16 (PDF p. 25).

## Evidence

The main declaration is `FrontierRL.Lag.checkedAtLag`. The [scope review](review/scope.md) compares the hypotheses and conclusions with the question. The [literature review](review/literature.md) gives earlier results and limits of the search. Priority remains unestablished.

[Check log and axioms](review/verification.json) · [Provenance](provenance.json) · [Research record](traces/) · [Checksums](SHA256SUMS) · [Corrections](../../../CONTRIBUTING.md)

## Credits

**Model design** · OpenAI (GPT-6.3 Astra, GPT-6.2 Sol)

**Compute** · OpenAI (inference), Synth Laboratories (local compute)

GPT-6.3 Astra produced the research, formalization and exposition. GPT-6.2 Sol supplied a separate AI review. The listed researchers posed the underlying question. This submission makes no claim of their endorsement.
