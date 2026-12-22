# When LUCB1 has a polynomial stopping tail

FRL-316 · Submission 1 · 22 December 2026 · **Lean checked** · Human review pending

[One-pager](summary.md) · [Paper](manuscript.md) · [Quiz and answers](exercise.md) · [Lean proof](lean/Solution.lean) · [Replay](../../../VERIFICATION.md)

No. With one 75% coin and two fair coins, the stopping time has a polynomial tail. Lower one fair coin’s chance of heads to 49% and the tail eventually falls exponentially.

Lean checks the three-arm counterexample. The written proof classifies unique-best Bernoulli instances with zero slack and gives the polynomial exponent. Earlier work identified related traps and UCB tail exponents.

## Question

[**Does the original LUCB1 stopping time have an exponential tail?**](../../../questions/FRL-316/v1/) · Revision 1

Kapilan Balagopalan, Tuan Ngo Nguyen, Yao Zhao, Kwang-Sung Jun. [Fixing the Loose Brake: Exponential-Tailed Stopping Time in Best Arm Identification](https://raw.githubusercontent.com/mlresearch/v267/main/assets/balagopalan25a/balagopalan25a.pdf#page=42). Appendix E, additional experiment observations; Table 1 on p. 3 and Definition 2.8 on p. 4 (PDF p. 42).

## Evidence

The main declaration is `FrontierRL.LUCB316.Certificate.checkedCounterexample`. The [scope review](review/scope.md) compares the hypotheses and conclusions with the question. The [literature review](review/literature.md) gives earlier results and limits of the search. Priority remains unestablished.

[Check log and axioms](review/verification.json) · [Provenance](provenance.json) · [Research record](traces/) · [Checksums](SHA256SUMS) · [Corrections](../../../CONTRIBUTING.md)

## Credits

**Model design** · OpenAI (GPT-6.3 Astra, GPT-6.2 Sol)

**Compute** · OpenAI (inference), Synth Laboratories (local compute)

GPT-6.3 Astra and GPT-6.2 Sol contributed the proof, formalization and exposition. Separate GPT-6.2 Sol sessions checked the correspondence with the question, prior work, written argument and an isolated Lean replay. The listed researchers posed the underlying question. This submission makes no claim of their endorsement.
