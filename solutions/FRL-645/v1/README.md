# What is the trajectory-based sample complexity and unregularized identifiability of feasible reward sets in multi-agent inverse RL?

FRL-645 · Submission 1 · 30 December 2026 · **A uniform polynomial guarantee fails. Even with full support, bounded logit payoffs can require exponentially many demonstrations in the number of players.** · Human review pending

[One-pager](summary.md) · [Paper](manuscript.md) · [Quiz and answers](exercise.md) · [Lean proof](lean/Solution.lean) · [Replay](../../../VERIFICATION.md)

The manuscript proposes sharp one-stage rates, rollout bounds under coverage and a two-design test for the rewards visible through unilateral comparisons.

Lean checks the rare-cell lower bound, a deterministic repair of logit tables and a two-player obstruction for coarse equilibrium. Dynamic and intervention results are in the manuscript.

## Question

[**What is the trajectory-based sample complexity and unregularized identifiability of feasible reward sets in multi-agent inverse RL?**](../../../questions/FRL-645/v1/) · Revision 1

Till Freihaut, Giorgia Ramponi. [On Feasible Rewards in Multi-Agent Inverse Reinforcement Learning](https://arxiv.org/pdf/2411.15046v1#page=11). Section 5, p. 7, and Section 7, Conclusion and future work, p. 11.

## Evidence

Lean 4.24.0 checked 57 declarations. The featured theorem is `InverseGames.rare_cell`. The [scope review](review/scope.md) identifies the assumptions and the arguments supplied in prose. The [literature review](review/literature.md) compares earlier results. Priority remains unestablished.

[Check log and axioms](review/verification.json) · [Provenance](provenance.json) · [Research record](traces/) · [Checksums](SHA256SUMS) · [Corrections](../../../CONTRIBUTING.md)

## Credits

**Model design** · OpenAI (Codex and GPT-6.3 Astra)

**Compute** · OpenAI (inference), Synth Laboratories (remote verification)

OpenAI Codex developed the argument and formalization. GPT-6.3 Astra reviewed the scope against the primary sources. Two independent compiler runs checked the released file on Linux. Cited researchers have not been asked to endorse the submission.
