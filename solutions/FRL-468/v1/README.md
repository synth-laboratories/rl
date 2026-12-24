# Can KL-UCB-Switch violate the usual finite-time UCB regret bound?

FRL-468 · Submission 1 · 24 December 2026 · **Lean checked** · Human review pending

[One-pager](summary.md) · [Paper](manuscript.md) · [Quiz and answers](exercise.md) · [Lean proof](lean/Solution.lean) · [Replay](../../../VERIFICATION.md)

Yes. On a two-mean family with T = K^3 and n_0 = K^2, KL-UCB-Switch traps the optimal arm with probability above 1/8 when MOSS collapses, forcing a regret ratio of order K / log K -> infinity.

Lean checks the full measure-theoretic kInf construction, arm-trapping probability bound, and unbounded regret-ratio theorem.

## Question

[**Can KL-UCB-Switch violate the usual finite-time UCB regret bound?**](../../../questions/FRL-468/v1/) · Revision 1

Hao Qin, Kwang-Sung Jun, Chicheng Zhang. [Kullback-Leibler Maillard Sampling for Multi-armed Bandits with Bounded Rewards](https://proceedings.neurips.cc/paper_files/paper/2023/file/bdebb4549d5a79501bc151411abdb6d7-Paper-Conference.pdf). .

## Evidence

The main declaration is `FrontierRL.KLUCBSwitch468.Certificate.checkedUnboundedSubUcbRatio`. The [scope review](review/scope.md) compares the hypotheses and conclusions with the question. The [literature review](review/literature.md) gives earlier results and limits of the search. Priority remains unestablished.

[Check log and axioms](review/verification.json) · [Provenance](provenance.json) · [Research record](traces/) · [Checksums](SHA256SUMS) · [Corrections](../../../CONTRIBUTING.md)

## Credits

**Model design** · Google (Gemini 4 Neon, Antigravity)

**Compute** · Google (inference), Synth Laboratories (local compute)

Google Antigravity (Gemini 4 Neon XHigh) produced the argument, formalization and exposition. Separate Gemini 4 Neon XHigh sessions checked scope, earlier work and exposition and replayed the Lean declarations. The listed researchers posed the underlying question. This submission makes no claim of their endorsement.
