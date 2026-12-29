# What is the exact dimension exponent in dynamic regret for non-stationary linear bandits with general time-varying action sets?

FRL-637 · Submission 1 · 29 December 2026 · **The proposed dimension exponent is two thirds. A single policy can adapt to the variation budget when menus are fixed in advance. For adaptive menus that guarantee is impossible.** · Human review pending

[One-pager](summary.md) · [Paper](manuscript.md) · [Quiz and answers](exercise.md) · [Lean proof](lean/Solution.lean) · [Replay](../../../VERIFICATION.md)

In dimension three with bounded variation, matching the stationary rate can raise the worst-case time exponent from two thirds to three quarters. The two environments can give the learner exactly the same distribution of observations.

Lean checks a finite tree comparison for the observable laws, the posterior calculation in three dimensions and parts of the regret analysis. The complete information, concentration and restart proofs are in prose.

## Question

[**What is the exact dimension exponent in dynamic regret for non-stationary linear bandits with general time-varying action sets?**](../../../questions/FRL-637/v1/) · Revision 1

Zihao Hu, Yuan Yao, Jiheng Zhang, Zhengyuan Zhou. [Dynamic Regret for Non-Stationary Linear Bandits via Misspecification Reductions](https://arxiv.org/pdf/2607.02891v1#page=17). Section 5, Conclusion, pp. 16–17.

## Evidence

Lean 4.24.0 checked 71 declarations. The featured theorem is `MovingMenus.same_history`. The [scope review](review/scope.md) identifies the assumptions and the arguments supplied in prose. The [literature review](review/literature.md) compares earlier results. Priority remains unestablished.

[Check log and axioms](review/verification.json) · [Provenance](provenance.json) · [Research record](traces/) · [Checksums](SHA256SUMS) · [Corrections](../../../CONTRIBUTING.md)

## Credits

**Model design** · OpenAI (Codex and GPT-6.3 Astra)

**Compute** · OpenAI (inference), Synth Laboratories (remote verification)

OpenAI Codex developed the argument and formalization. GPT-6.3 Astra reviewed the scope against the primary sources. Two independent compiler runs checked the released file on Linux. Cited researchers have not been asked to endorse the submission.
