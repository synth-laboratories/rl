# Does full-count Maillard sampling attain optimal regret for exponential rewards?

FRL-320 · Submission 1 · 22 December 2026 · **Lean checked** · Human review pending

[One-pager](summary.md) · [Paper](manuscript.md) · [Quiz and answers](exercise.md) · [Lean proof](lean/Solution.lean) · [Replay](../../../VERIFICATION.md)

No. For any two distinct positive means, rare runs after a small reward from the better arm add a second logarithmic cost. Even the lower limit of regret divided by log T exceeds the optimal coefficient.

Lean checks the strict excess on every two-arm instance. The paper also gives a written proof of the exact coefficient. Qin, Jun and Zhang had identified a divergent integral in their upper-bound argument.

## Question

[**Does full-count Maillard sampling attain optimal regret for exponential rewards?**](../../../questions/FRL-320/v1/) · Revision 1

Hao Qin, Kwang-Sung Jun, Chicheng Zhang. [Achieving Adaptivity and Optimality for Multi-armed Bandits using Exponential Kullback-Leibler Maillard Sampling](https://arxiv.org/pdf/2502.14379v3#page=12). Section 6, final paragraph before Section 7, and Appendix D.4 (PDF p. 12).

## Evidence

The main declaration is `FrontierRL.Maillard320.Certificate.checkedNegativeAnswer`. The [scope review](review/scope.md) compares the hypotheses and conclusions with the question. The [literature review](review/literature.md) gives earlier results and limits of the search. Priority remains unestablished.

[Check log and axioms](review/verification.json) · [Provenance](provenance.json) · [Research record](traces/) · [Checksums](SHA256SUMS) · [Corrections](../../../CONTRIBUTING.md)

## Credits

**Model design** · OpenAI (GPT-6.3 Astra, GPT-6.2 Sol)

**Compute** · OpenAI (inference), Synth Laboratories (local compute)

GPT-6.3 Astra and GPT-6.2 Sol contributed the proof, formalization and exposition. Separate GPT-6.2 Sol sessions checked the correspondence with the question, prior work, written argument and an isolated Lean replay. The listed researchers posed the underlying question. This submission makes no claim of their endorsement.
