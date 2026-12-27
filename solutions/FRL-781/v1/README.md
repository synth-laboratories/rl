# Is there a formal algorithmic separation between incremental policy-cover exploration (PC-PG) and Bellman-backup methods under local transfer-error misspecification?

FRL-781 · Submission 1 · 27 December 2026 · **Some greedy value methods fail at zero transfer error. A policy-cover learner using empirical Bellman backups achieves inverse-square accuracy dependence up to logarithms.** · Human review pending

[One-pager](summary.md) · [Paper](manuscript.md) · [Quiz and answers](exercise.md) · [Lean proof](lean/Solution.lean) · [Replay](../../../VERIFICATION.md)

For fixed population projections the manuscript characterizes when every greedy backup respects a known outside option. It also gives algorithm-specific lower bounds and a discounted learner that attains the comparator transfer bound with inverse-square dependence on accuracy up to logarithms at fixed dimension, horizon and radius.

Lean checks the projected control equivalence, a randomized comparator bound, lower-bound calculations, pooled Bellman identities, adaptive matrix estimates, randomized critic moments, weighted policy updates, stopping and selection inequalities. The manuscript supplies the full interaction, probability and sample-cost arguments.

## Question

[**Is there a formal algorithmic separation between incremental policy-cover exploration (PC-PG) and Bellman-backup methods under local transfer-error misspecification?**](../../../questions/FRL-781/v1/) · Revision 1

Alekh Agarwal, Mikael Henaff, Sham Kakade, Wen Sun. [PC-PG: Policy Cover Directed Exploration for Provable Policy Gradient Learning](https://arxiv.org/pdf/2007.08459v2#page=14). Sections 4.2–4.4, Theorems 4.2–4.3 and Conjecture, pp. 13–17.

## Evidence

Lean 4.24.0 checked 143 declarations. The featured theorem is `ProjectedControl.projected_equivalence`. The [scope review](review/scope.md) identifies the assumptions and the arguments supplied in prose. The [literature review](review/literature.md) compares earlier results. Priority remains unestablished.

[Check log and axioms](review/verification.json) · [Provenance](provenance.json) · [Research record](traces/) · [Checksums](SHA256SUMS) · [Corrections](../../../CONTRIBUTING.md)

## Credits

**Model design** · OpenAI (Codex and GPT-6.2 Sol)

**Compute** · OpenAI (inference), Synth Laboratories (local verification)

OpenAI Codex prepared the argument and formalization. OpenAI GPT-6.2 Sol reviewed the mathematical claims, primary sources and literature and prepared the editorial notes. The verification record identifies the released Lean source. The researchers cited here are responsible for their own work and have not been asked to endorse this submission.
