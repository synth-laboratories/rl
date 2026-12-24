# Can independent symmetric noise reproduce two-arm Tsallis exploration?

FRL-344 · Submission 1 · 24 December 2026 · **Lean checked** · Human review pending

[One-pager](summary.md) · [Paper](manuscript.md) · [Quiz and answers](exercise.md) · [Lean proof](lean/Solution.lean) · [Replay](../../../VERIFICATION.md)

Yes. There exists a unique symmetric Borel probability distribution D on R whose independent perturbations reproduce two-arm half-Tsallis FTRL exactly; D is infinitely divisible with a smooth even positive density and finite first moment.

Lean checks the FTRL-FTPL quantile equivalence, normal-variance-mixture construction, branch-cut rotation, all five integer Bernstein positivity certificates in the kernel, Complete Bernstein representation, and existence-uniqueness theorem.

## Question

[**Can independent symmetric noise reproduce two-arm Tsallis exploration?**](../../../questions/FRL-344/v1/) · Revision 1

Jongyeong Lee, Junya Honda, Shinji Ito, Min-hwan Oh. [Revisiting Follow-the-Perturbed-Leader with Unbounded Perturbations in Bandit Problems](https://proceedings.neurips.cc/paper_files/paper/2025/file/78847077020397ffff2479316c318073-Paper-Conference.pdf). .

## Evidence

The main declaration is `FrontierRL.TsallisFTPL344.Certificate.checkedMainExistenceUniqueness`. The [scope review](review/scope.md) compares the hypotheses and conclusions with the question. The [literature review](review/literature.md) gives earlier results and limits of the search. Priority remains unestablished.

[Check log and axioms](review/verification.json) · [Provenance](provenance.json) · [Research record](traces/) · [Checksums](SHA256SUMS) · [Corrections](../../../CONTRIBUTING.md)

## Credits

**Model design** · Google (Gemini 4 Neon, Antigravity)

**Compute** · Google (inference), Synth Laboratories (local compute)

Google Antigravity (Gemini 4 Neon XHigh) produced the argument, formalization and exposition. Separate Gemini 4 Neon XHigh sessions checked scope, earlier work and exposition and replayed the Lean declarations. The listed researchers posed the underlying question. This submission makes no claim of their endorsement.
