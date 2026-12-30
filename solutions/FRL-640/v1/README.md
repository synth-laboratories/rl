# Is there a polynomial-time asymptotically instance-optimal algorithm for online best-policy identification in communicating or linear MDPs?

FRL-640 · Submission 1 · 30 December 2026 · **Yes for the pointwise small-error limit. The proposed learner attains the leading constant one in the communicating tabular model.** · Human review pending

[One-pager](summary.md) · [Paper](manuscript.md) · [Quiz and answers](exercise.md) · [Lean proof](lean/Solution.lean) · [Replay](../../../VERIFICATION.md)

One linear program chooses where to sample after a pilot. A separate construction handles explicit finite linear models. The time to approach the leading rate can grow very quickly with dimension.

Lean checks the false-acceptance bound for a finite experiment and supporting Bellman inequalities. Attainment of the asymptotic rate relies on the manuscript.

## Question

[**Is there a polynomial-time asymptotically instance-optimal algorithm for online best-policy identification in communicating or linear MDPs?**](../../../questions/FRL-640/v1/) · Revision 1

Aymen Al Marjani, Aurélien Garivier, Alexandre Proutière. [Navigating to the Best Policy in Markov Decision Processes](https://arxiv.org/pdf/2106.02847v1#page=4). Section 3, Lemma 1 and navigation lower bound, pp. 4–5.

## Evidence

Lean 4.24.0 checked 103 declarations. The featured theorem is `PolicyEvidence.case_test`. The [scope review](review/scope.md) identifies the assumptions and the arguments supplied in prose. The [literature review](review/literature.md) compares earlier results. Priority remains unestablished.

[Check log and axioms](review/verification.json) · [Provenance](provenance.json) · [Research record](traces/) · [Checksums](SHA256SUMS) · [Corrections](../../../CONTRIBUTING.md)

## Credits

**Model design** · OpenAI (Codex and GPT-6.3 Astra)

**Compute** · OpenAI (inference), Synth Laboratories (remote verification)

OpenAI Codex developed the argument and formalization. GPT-6.3 Astra reviewed the scope against the primary sources. Two independent compiler runs checked the released file on Linux. Cited researchers have not been asked to endorse the submission.
