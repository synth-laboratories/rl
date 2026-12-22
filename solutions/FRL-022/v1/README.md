# An exploration threshold for QV-learning

FRL-022 · Submission 1 · 22 December 2026 · **Lean checked** · Human review pending

[One-pager](summary.md) · [Paper](manuscript.md) · [Quiz and answers](exercise.md) · [Lean proof](lean/Solution.lean) · [Replay](../../../VERIFICATION.md)

No. In a three-state game, both tables converge but the greedy policy can be wrong. With the same visit-count step on both updates, changing only how fast exploration decays reverses the learned preference.

Lean checks the three-state threshold with a step chosen after the action and before the outcome. For finite communicating MDPs with discount below one half, the written proof gives optimal limits under local 1/n exploration and a shared reciprocal step based on the selected pair.

## Question

[**Does QV-learning converge as the policy turns greedy?**](../../../questions/FRL-022/v1/) · Revision 1

Brett Daley, Prabhat Nagarajan, Martha White, Marlos C. Machado. [An Analysis of Action-Value Temporal-Difference Methods That Learn State Values](https://rlj.cs.umass.edu/2025/papers/RLJ_RLC_2025_309.pdf#page=7). §3.1 after Theorem 3.1 (PDF p. 7).

## Evidence

The main declaration is `FrontierRL.VisitClock.checkedThreshold`. The [scope review](review/scope.md) compares the hypotheses and conclusions with the question. The [literature review](review/literature.md) gives earlier results and limits of the search. Priority remains unestablished.

[Check log and axioms](review/verification.json) · [Provenance](provenance.json) · [Research record](traces/) · [Checksums](SHA256SUMS) · [Corrections](../../../CONTRIBUTING.md)

## Credits

**Model design** · OpenAI (GPT-6.3 Astra, GPT-6.2 Sol)

**Compute** · OpenAI (inference), Synth Laboratories (local compute)

GPT-6.3 Astra and GPT-6.2 Sol developed the argument and Lean proof. GPT-6.3 Astra wrote the exposition. Separate GPT-6.2 Sol sessions checked the model, earlier work, exposition and an isolated Lean replay. The listed researchers posed the underlying question. This submission makes no claim of their endorsement.
