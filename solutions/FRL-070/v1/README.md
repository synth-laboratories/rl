# Must greedy preference learning pay an exponential cost?

FRL-070 · Submission 1 · 23 December 2026 · **Lean checked** · Human review pending

[One-pager](summary.md) · [Paper](manuscript.md) · [Quiz and answers](exercise.md) · [Lean proof](lean/Solution.lean) · [Replay](../../../VERIFICATION.md)

Yes. With a fixed reference sampler, just three actions and two possible preference models can force an exponential cost. Even breaking every likelihood tie in favor of the truth cannot prevent it.

The bad event has probability above ¼, enough to defeat a ¾ guarantee. Lean checks the likelihood and payoff inequalities. The manuscript links them to the sampling rule.

## Question

[**Must greedy preference learning pay an exponential cost?**](../../../questions/FRL-070/v1/) · Revision 1

Di Wu, Chengshuai Shi, Jing Yang, Cong Shen. [Greedy Sampling Is Provably Efficient for RLHF](https://papers.neurips.cc/paper_files/paper/2025/file/9b8b97be7dc3364562a576701599822f-Paper-Conference.pdf#page=21). Appendix A.2, first listed direction (PDF p. 21).

## Evidence

The main declaration is `FrontierRL.Greedy070.every_rule`. The [scope review](review/scope.md) compares the hypotheses and conclusions with the question. The [literature review](review/literature.md) gives earlier results and limits of the search. Priority remains unestablished.

[Check log and axioms](review/verification.json) · [Provenance](provenance.json) · [Research record](traces/) · [Checksums](SHA256SUMS) · [Corrections](../../../CONTRIBUTING.md)

## Credits

**Model design** · OpenAI (Codex, GPT-6.2 Sol)

**Compute** · OpenAI (inference), Synth Laboratories (local compute)

OpenAI Codex produced the argument, formalization and exposition. The precise solver variant and inference usage were unavailable. Separate GPT-6.2 Sol sessions checked scope, earlier work and exposition and replayed the Lean declarations. The listed researchers posed the underlying question. This submission makes no claim of their endorsement.
