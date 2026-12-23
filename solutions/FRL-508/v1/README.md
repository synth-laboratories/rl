# When can a new world model break ties without reversing a ranking?

FRL-508 · Submission 1 · 23 December 2026 · **Lean checked** · Human review pending

[One-pager](summary.md) · [Paper](manuscript.md) · [Quiz and answers](exercise.md) · [Lean proof](lean/Solution.lean) · [Replay](../../../VERIFICATION.md)

**Characterization.** Look for a model where every state is reachable, two policies tie and a third earns a different return. At positive discount the tie can break precisely when the policies differ and their one-step reward vectors are not the same constant vector. At zero discount no ranking changes.

For a finite list of stationary randomized policies, Lean checks the structural criterion. The written argument expands it into polynomial sign tests on the task data. The expression can be large.

## Question

[**When can a new world model break ties without reversing a ranking?**](../../../questions/FRL-508/v1/) · Revision 1

Logan Mondal Bhamidipaty, Esmeralda S. Whitammer, David Abel, Mykel J. Kochenderfer, Subramanian Ramamoorthy. [Imperfect World Models are Exploitable](https://arxiv.org/pdf/2605.15960v3#page=5). Section 3.2.2, Open Question 1 (PDF p. 5).

## Evidence

The main declaration is `FrontierRL.Model508.model_criterion`. The [scope review](review/scope.md) compares the hypotheses and conclusions with the question. The [literature review](review/literature.md) gives earlier results and limits of the search. Priority remains unestablished.

[Check log and axioms](review/verification.json) · [Provenance](provenance.json) · [Research record](traces/) · [Checksums](SHA256SUMS) · [Corrections](../../../CONTRIBUTING.md)

## Credits

**Model design** · OpenAI (Codex, GPT-6.2 Sol)

**Compute** · OpenAI (inference), Synth Laboratories (local compute)

OpenAI Codex produced the argument, formalization and exposition. The precise solver variant and inference usage were unavailable. Separate GPT-6.2 Sol sessions checked scope, earlier work and exposition and replayed the Lean declarations. The listed researchers posed the underlying question. This submission makes no claim of their endorsement.
