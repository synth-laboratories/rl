# Can censored budget allocation attain logarithmic regret?

FRL-567 · Submission 1 · 23 December 2026 · **Lean checked** · Human review pending

[One-pager](summary.md) · [Paper](manuscript.md) · [Quiz and answers](exercise.md) · [Lean proof](lean/Solution.lean) · [Replay](../../../VERIFICATION.md)

Yes. With known power curves and positive reward means, expected regret grows at most logarithmically. A two-task family gives a matching worst-case rate even with full reward feedback.

Lean checks the power-curve inequalities, moment estimates and block sums. The manuscript builds the learner, justifies the conditional moments and derives the posterior law for the lower bound.

## Question

[**Can censored budget allocation attain logarithmic regret?**](../../../questions/FRL-567/v1/) · Revision 1

François Bachoc, Nicolò Cesa-Bianchi, Tommaso Cesari, Roberto Colomboni. [Online Budget Allocation with Censored Semi-Bandit Feedback](https://arxiv.org/pdf/2508.05844v3#page=7). Section 2, Remark 2, PDF and printed p. 7. Section 1.1, pp. 2–3, specifies the feedback and regret. Assumption 1 and Theorem 1, p. 6, give the power-curve regime and the squared-logarithm bound. (PDF p. 7).

## Evidence

The main declaration is `FrontierRL.Censor567.logarithmic`. The [scope review](review/scope.md) compares the hypotheses and conclusions with the question. The [literature review](review/literature.md) gives earlier results and limits of the search. Priority remains unestablished.

[Check log and axioms](review/verification.json) · [Provenance](provenance.json) · [Research record](traces/) · [Checksums](SHA256SUMS) · [Corrections](../../../CONTRIBUTING.md)

## Credits

**Model design** · OpenAI (Codex, GPT-6.2 Sol)

**Compute** · OpenAI (inference), Synth Laboratories (local compute)

OpenAI Codex produced the argument, formalization and exposition. The precise solver variant and inference usage were unavailable. Separate GPT-6.2 Sol sessions checked scope, earlier work and exposition and replayed the Lean declarations. The listed researchers posed the underlying question. This submission makes no claim of their endorsement.
