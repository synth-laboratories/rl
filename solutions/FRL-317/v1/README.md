# Ordinary averages after adaptive Neyman allocation

FRL-317 · Submission 1 · 22 December 2026 · **Lean checked** · Human review pending

[One-pager](summary.md) · [Paper](manuscript.md) · [Quiz and answers](exercise.md) · [Lean proof](lean/Solution.lean) · [Replay](../../../VERIFICATION.md)

Yes. With two Gaussian arms and fixed variance bounds, clipped Neyman allocation and ordinary sample means attain the local error exponent of an allocation that knows both variances.

Lean derives the local bound from the Gaussian prefix laws and the conditional sampling rule. The paper verifies these inputs and gives a stronger comparison at every budget using Wu and Zhou’s conditional law.

## Question

[**Can comparing ordinary sample means match the local optimal error exponent?**](../../../questions/FRL-317/v1/) · Revision 1

Masahiro Kato. [Neyman Allocation for Two-Armed Gaussian Best-Arm Identification with Unknown Variances](https://iaiai.org/conference/aai2025-proc/pdfs/IIAI-AAI2025-6mCqpKXTrYfFEjgyyyOyrf/993700a735/993700a735.pdf#page=7). Appendix B, conjecture and definition of NA-SA on pp. 7–8 (printed pp. 741–742); Section II.A on p. 2 (PDF p. 7).

## Evidence

The main declaration is `FrontierRL.Neyman317.Certificate.checkedLocalOptimalRecommendationRate`. The [scope review](review/scope.md) compares the hypotheses and conclusions with the question. The [literature review](review/literature.md) gives earlier results and limits of the search. Priority remains unestablished.

[Check log and axioms](review/verification.json) · [Provenance](provenance.json) · [Research record](traces/) · [Checksums](SHA256SUMS) · [Corrections](../../../CONTRIBUTING.md)

## Credits

**Model design** · OpenAI (GPT-6.3 Astra, GPT-6.2 Sol)

**Compute** · OpenAI (inference), Synth Laboratories (local compute)

GPT-6.3 Astra and GPT-6.2 Sol contributed the proof, formalization and exposition. Separate GPT-6.2 Sol sessions checked the correspondence with the question, prior work, written argument and an isolated Lean replay. The listed researchers posed the underlying question. This submission makes no claim of their endorsement.
