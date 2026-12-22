# When hindsight training forgets a goal

FRL-275 · Submission 1 · 22 December 2026 · **Lean checked** · Human review pending

[One-pager](summary.md) · [Paper](manuscript.md) · [Quiz and answers](exercise.md) · [Lean proof](lean/Solution.lean) · [Replay](../../../VERIFICATION.md)

No. With arbitrarily small transition noise, every accumulation point of the policy chooses the wrong switch at one command. At zero noise the agent learns the right switch in one update. The average score from the original starts still approaches the optimum.

Lean checks every limiting policy, the time scale of forgetting and the exact effect of starting more episodes at that command. The theorem concerns exact population updates with all segments relabeled by their achieved goal.

## Question

[**Can hindsight training stay near optimal when deterministic moves become slightly noisy?**](../../../questions/FRL-275/v1/) · Revision 1

Miroslav Štrupl, Oleg Szehr, Francesco Faccio, Dylan R. Ashley, Rupesh Kumar Srivastava, Jürgen Schmidhuber. [On the Convergence and Stability of Upside-Down Reinforcement Learning, Goal-Conditioned Supervised Learning, and Online Decision Transformers](https://arxiv.org/pdf/2502.05672v2#page=84). Section 10.2, relative continuity beyond the special cases of Theorems 25 and 31 (PDF p. 84).

## Evidence

The main declaration is `FrontierRL.Hindsight.checkedFailure`. The [scope review](review/scope.md) compares the hypotheses and conclusions with the question. The [literature review](review/literature.md) gives earlier results and limits of the search. Priority remains unestablished.

[Check log and axioms](review/verification.json) · [Provenance](provenance.json) · [Research record](traces/) · [Checksums](SHA256SUMS) · [Corrections](../../../CONTRIBUTING.md)

## Credits

**Model design** · OpenAI (GPT-6.3 Astra, GPT-6.2 Sol)

**Compute** · OpenAI (inference), Synth Laboratories (local compute)

GPT-6.3 Astra and GPT-6.2 Sol developed the argument and Lean proof. GPT-6.3 Astra wrote the exposition. Separate GPT-6.2 Sol sessions checked the model, earlier work, exposition and an isolated Lean replay. The listed researchers posed the underlying question. This submission makes no claim of their endorsement.
