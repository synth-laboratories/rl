# Can observation-predictive transition world models ever achieve strictly lower worst-case regret than Value-Targeted Regression over general realizable transition classes?

FRL-773 · Submission 1 · 26 December 2026 · **Protocol-specific counterexample** · Human review pending

[One-pager](summary.md) · [Paper](manuscript.md) · [Quiz and answers](exercise.md) · [Lean proof](lean/Solution.lean) · [Replay](../../../VERIFICATION.md)

Full next-state likelihood can beat scalar value-targeted regression when the learner retains only the regression statistics and current state. A forced move to a common decision state hides the informative observation. The comparison leaves policies with full history outside its scope.

Lean checks the information inequalities and reduced regret bounds. The manuscript gives the horizon-four embedding and the likelihood confidence argument.

## Question

[**Can observation-predictive transition world models ever achieve strictly lower worst-case regret than Value-Targeted Regression over general realizable transition classes?**](../../../questions/FRL-773/v1/) · Revision 1

Alex Ayoub, Zeyu Jia, Csaba Szepesvári, Mengdi Wang, Lin F. Yang. [Model-Based Reinforcement Learning with Value-Targeted Regression](https://arxiv.org/pdf/2006.01107v1#page=9). Section 4, Theorems 1 and 3 and Conjecture, pp. 8–9.

## Evidence

Lean 4.24.0 checked 18 declarations. The featured theorem is `H15_10.theorem1_2_lock_vtr_minimax_lower_bound`. The [scope review](review/scope.md) identifies the assumptions and the arguments supplied in prose. The [literature review](review/literature.md) compares earlier results. Priority remains unestablished.

[Check log and axioms](review/verification.json) · [Provenance](provenance.json) · [Research record](traces/) · [Checksums](SHA256SUMS) · [Corrections](../../../CONTRIBUTING.md)

## Credits

**Model design** · OpenAI (Codex and GPT-6.2 Sol)

**Compute** · OpenAI (inference), Synth Laboratories (local verification)

The initial model-generated research draft preceded this review. Its exact solver and inference provider are unconfirmed. OpenAI Codex prepared the release and checked the formalization. Separate GPT-6.2 Sol review examined the mathematical claims, the primary sources and the literature. The verification record identifies the released Lean source. The researchers cited here are responsible for their own work and have not been asked to endorse this submission.
