# Does plain frequentist information-directed sampling achieve a non-asymptotic finite-time instance-dependent regret bound in linear bandits?

FRL-648 · Submission 1 · 30 December 2026 · **No uniform guarantee holds as stated. On actions of norm at most one, separate scores can cost √(T log T) in regret while the pairwise score gives logarithmic regret.** · Human review pending

[One-pager](summary.md) · [Paper](manuscript.md) · [Quiz and answers](exercise.md) · [Lean proof](lean/Solution.lean) · [Replay](../../../VERIFICATION.md)

The proposed analysis gives the leading constant for separate scores on each fixed finite instance with a nonzero best vector and rank at least two. It also gives the pairwise allocation on orthogonal arms.

Lean checks a finite lower bound from the two-arm sampling decision. The general rate and allocation proofs use the manuscript.

## Question

[**Does plain frequentist information-directed sampling achieve a non-asymptotic finite-time instance-dependent regret bound in linear bandits?**](../../../questions/FRL-648/v1/) · Revision 1

Johannes Kirschner, Tor Lattimore, Claire Vernade, Csaba Szepesvári. [Asymptotically Optimal Information-Directed Sampling](https://arxiv.org/pdf/2011.05944v1#page=14). Section 3.1, p. 14, and Section 6, p. 37.

## Evidence

Lean 4.24.0 checked 85 declarations. The featured theorem is `DirectSampling.separation`. The [scope review](review/scope.md) identifies the assumptions and the arguments supplied in prose. The [literature review](review/literature.md) compares earlier results. Priority remains unestablished.

[Check log and axioms](review/verification.json) · [Provenance](provenance.json) · [Research record](traces/) · [Checksums](SHA256SUMS) · [Corrections](../../../CONTRIBUTING.md)

## Credits

**Model design** · OpenAI (Codex and GPT-6.3 Astra)

**Compute** · OpenAI (inference), Synth Laboratories (remote verification)

OpenAI Codex developed the argument and formalization. GPT-6.3 Astra reviewed the scope against the primary sources. Two independent compiler runs checked the released file on Linux. Cited researchers have not been asked to endorse the submission.
