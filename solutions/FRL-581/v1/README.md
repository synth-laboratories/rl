# Are complete return cycles enough for optimal variance estimation?

FRL-581 · Submission 1 · 23 December 2026 · **Lean checked** · Human review pending

[One-pager](summary.md) · [Paper](manuscript.md) · [Quiz and answers](exercise.md) · [Lean proof](lean/Solution.lean) · [Replay](../../../VERIFICATION.md)

Yes. Complete return cycles attain the best worst-case order of mean squared error. With n transitions and a bound h on the expected time to hit or return to the chosen state, that order is the smaller of h² and h³/n.

Lean checks the fixed-record bound for finite cycle laws under moment hypotheses and a two-law lower bound for flip observations. The paper derives the hypotheses and identifies both experiments with chains.

## Question

[**Are complete return cycles enough for optimal variance estimation?**](../../../questions/FRL-581/v1/) · Revision 1

Shubhada Agrawal, Prashanth L. A., Siva Theja Maguluri. [Markov Chain Variance Estimation: A Stochastic Approximation Approach](https://arxiv.org/pdf/2409.05733v2#page=25). Section 1.2, regenerative simulation, p. 5, and §6, fourth direction, p. 25 (PDF p. 25).

## Evidence

The main declaration is `FrontierRL.Cycles.fixed_record_mse`. The [scope review](review/scope.md) compares the hypotheses and conclusions with the question. The [literature review](review/literature.md) gives earlier results and limits of the search. Priority remains unestablished.

[Check log and axioms](review/verification.json) · [Provenance](provenance.json) · [Research record](traces/) · [Checksums](SHA256SUMS) · [Corrections](../../../CONTRIBUTING.md)

## Credits

**Model design** · OpenAI (Codex, GPT-6.2 Sol)

**Compute** · OpenAI (inference), Synth Laboratories (local compute)

OpenAI Codex produced the argument, formalization and exposition. The precise solver variant and inference usage were unavailable. Separate GPT-6.2 Sol sessions checked scope, earlier work and exposition and replayed the Lean declarations. The listed researchers posed the underlying question. This submission makes no claim of their endorsement.
