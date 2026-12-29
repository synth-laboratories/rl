# Can optimal memoryless stochastic policies in discounted POMDPs be approximated to a constant factor in polynomial time?

FRL-603 · Submission 1 · 29 December 2026 · **The proposed reduction makes any fixed positive approximation ratio NP-hard with just two states per observation.** · Human review pending

[One-pager](summary.md) · [Paper](manuscript.md) · [Quiz and answers](exercise.md) · [Lean proof](lean/Solution.lean) · [Replay](../../../VERIFICATION.md)

Discount 1/2, binary actions and deterministic transitions suffice. A separate average-reward family forces exponentially many bits in one probability even for a fixed ratio when policies use ordinary fractions.

Lean checks the conflicting tests, discounted separation, restart estimates, exact feasible interval for the pair chain and parts of the precision argument. The complexity reductions, encoding bounds and full verification algorithm are paper proofs.

## Question

[**Can optimal memoryless stochastic policies in discounted POMDPs be approximated to a constant factor in polynomial time?**](../../../questions/FRL-603/v1/) · Revision 1

Kamyar Azizzadenesheli, Alessandro Lazaric, Animashree Anandkumar. [Open Problem: Approximate Planning of POMDPs in the class of Memoryless Policies](https://arxiv.org/pdf/1608.04996v1#page=1). Section 1, p. 1, and Section 3, Open Problem, p. 3.

## Evidence

Lean 4.24.0 checked 53 declarations. The featured theorem is `Reactive.discounted_gap`. The [scope review](review/scope.md) identifies the assumptions and the arguments supplied in prose. The [literature review](review/literature.md) compares earlier results. Priority remains unestablished.

[Check log and axioms](review/verification.json) · [Provenance](provenance.json) · [Research record](traces/) · [Checksums](SHA256SUMS) · [Corrections](../../../CONTRIBUTING.md)

## Credits

**Model design** · OpenAI (Codex and GPT-6.3 Astra)

**Compute** · OpenAI (inference), Synth Laboratories (remote verification)

OpenAI Codex developed the argument and formalization. GPT-6.3 Astra reviewed the scope against the primary sources. Two independent compiler runs checked the released file on Linux. Cited researchers have not been asked to endorse the submission.
