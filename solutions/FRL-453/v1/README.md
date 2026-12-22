# Does finite-candidate TD InfoNCE fitting recover the true successor measure?

FRL-453 · Submission 1 · 22 December 2026 · **Lean checked** · Human review pending

[One-pager](summary.md) · [Paper](manuscript.md) · [Quiz and answers](exercise.md) · [Lean proof](lean/Solution.lean) · [Replay](../../../VERIFICATION.md)

No. In a two-state chain with two candidates, every exact fit sequence converges to the wrong future distribution. The limiting maximum row error in ℓ₁ is 2/99.

Lean checks the two-candidate example from every starting table. The written proof gives a nonzero error for every finite list size in that chain and a large-list expansion for general full-support finite models. The result concerns exact population fits with shared candidates and frozen old weights.

## Question

[**Does finite-candidate TD InfoNCE fitting recover the true successor measure?**](../../../questions/FRL-453/v1/) · Revision 1

Chongyi Zheng, Ruslan Salakhutdinov, Benjamin Eysenbach. [Contrastive Difference Predictive Coding](https://proceedings.iclr.cc/paper_files/paper/2024/file/d0528732673f7535f457e8109b0cbf06-Paper-Conference.pdf#page=9). Section 5, Limitations, with Equation 10 on p. 5 and Appendix A on pp. 16–17 (PDF p. 9).

## Evidence

The main declaration is `FrontierRL.Contrast453.Certificate.checkedCounterexample`. The [scope review](review/scope.md) compares the hypotheses and conclusions with the question. The [literature review](review/literature.md) gives earlier results and limits of the search. Priority remains unestablished.

[Check log and axioms](review/verification.json) · [Provenance](provenance.json) · [Research record](traces/) · [Checksums](SHA256SUMS) · [Corrections](../../../CONTRIBUTING.md)

## Credits

**Model design** · OpenAI (GPT-6.3 Astra, GPT-6.2 Sol)

**Compute** · OpenAI (inference), Synth Laboratories (local compute)

GPT-6.3 Astra and GPT-6.2 Sol contributed the proof, formalization and exposition. Separate GPT-6.2 Sol sessions checked the correspondence with the question, prior work, written argument and an isolated Lean replay. The listed researchers posed the underlying question. This submission makes no claim of their endorsement.
