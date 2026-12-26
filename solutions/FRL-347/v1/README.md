# Can deterministic Top Two explore every arm quickly enough without forced exploration?

FRL-347 · Submission 1 · 26 December 2026 · **Exponential exploration without forced pulls for distinct Gaussian means** · Human review pending

[One-pager](summary.md) · [Paper](manuscript.md) · [Quiz and answers](exercise.md) · [Lean proof](lean/Solution.lean) · [Replay](../../../VERIFICATION.md)

The original deterministic rule has a finite expected time to permanent correct leadership and sufficient exploration. The tail decays exponentially, and all counts eventually grow at least linearly. The manuscript also determines when an added logarithmic challenger penalty restores a finite mean in the presence of inferior ties and gives a pairwise stopping test with a sharp second term.

Lean proves the stated Gaussian exploration conclusion, a common bound over tie choices, an infinite-moment obstruction with equal inferior means and a finite tracking estimate. The full tie classification, stopping-time expansions, optimal quantiles and moderate deviations use further arguments in the manuscript.

## Question

[**Can deterministic Top Two explore every arm quickly enough without forced exploration?**](../../../questions/FRL-347/v1/) · Revision 1

Marc Jourdan. [Solving Pure Exploration Problems with the Top Two Approach](https://pepite-depot.univ-lille.fr/LIBRE/EDMADIS/2024/2024ULILB011.pdf#page=70). Section 2.3.3, immediately after Lemma 2.12 (printed p. 58); Equation (2.22), PDF p. 69.

## Evidence

Lean 4.24.0 checked 166 declarations. The featured theorem is `TopTwo.first_delay`. The [scope review](review/scope.md) identifies the assumptions and the arguments supplied in prose. The [literature review](review/literature.md) compares earlier results. Priority remains unestablished.

[Check log and axioms](review/verification.json) · [Provenance](provenance.json) · [Research record](traces/) · [Checksums](SHA256SUMS) · [Corrections](../../../CONTRIBUTING.md)

## Credits

**Model design** · OpenAI (Codex and GPT-6.2 Sol)

**Compute** · OpenAI (inference), Synth Laboratories (local verification)

OpenAI Codex prepared the argument and formalization. OpenAI GPT-6.2 Sol reviewed the mathematical claims, primary sources and literature and prepared the editorial notes. The verification record identifies the released Lean source. The researchers cited here are responsible for their own work and have not been asked to endorse this submission.
