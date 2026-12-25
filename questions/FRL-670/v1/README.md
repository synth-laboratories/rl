# Can quantum shadow tomography eliminate the remaining log m factor to match the classical copy complexity?

FRL-670 · Revision 1 · Open question · Adapted from the formulation of 5 Oct 2026 · [FrontierRL](https://frontierrltheory.com/questions/frl-670.html)

Learning theory › Quantum learning theory · Shadow tomography · Dimension-independent copy complexity

Online shadow tomography now matches classical adaptive data analysis rates, and pretty good measurements achieved dimension-independent O(log(m) log(m/δ)/ε²) copy complexity for offline shadow tomography. Can the remaining log m factor be eliminated to match the classical Θ(log(m/δ)/ε²) bound?

## Formulation

Given N identical copies ρ^(⊗N) of an unknown d-dimensional quantum density matrix ρ (ρ ⪰ 0, tr(ρ) = 1) and explicit descriptions of m known bounded Hermitian observables O_1, …, O_m with operator norm at most 1 (or two-outcome POVM elements 0 ⪯ E_i ⪯ I_d), a quantum algorithm performs an arbitrary joint entangled measurement on ρ^(⊗N) and outputs estimates b̂_1, …, b̂_m satisfying max_{i in [m]} |b̂_i − tr(O_i ρ)| ≤ ε with probability at least 1 − δ.

$$
\Pr\!\left[\max_{1\le i\le m}\bigl|\widehat{b}_i - \operatorname{tr}(O_i\rho)\bigr|\le\varepsilon\right]\ge 1-\delta,\qquad N = \Theta\!\left(\frac{\log(m/\delta)}{\varepsilon^2}\right).
$$

Determine the exact dimension-independent copy complexity of quantum shadow tomography as a function of (m, ε, δ): specifically, does there exist a quantum measurement protocol achieving O(log(m/δ)/ε²) copies (for example by resolving the Pretty Good Measurement Decay Conjecture or via a non-PGM measurement), or does non-commutativity enforce an unavoidable ω(log(m/δ)/ε²) separation?

## What the evidence establishes

- **Chen et al. · 31 Jul 2026** · [Abstract, p. 1, and Section 1, p. 3, p. 1](<https://arxiv.org/pdf/2607.29686v1#page=1>) — Resolves online shadow tomography to match classical adaptive data analysis rates via a quantum excitation decomposition, sharpening the contrast with offline copy complexity.
- **Grewal et al. · 5 Oct 2026** · [Theorems 1.1–1.2, pp. 3–4, and Conjecture 2.1, pp. 8–11, p. 3](<https://arxiv.org/pdf/2610.06781v1#page=3>) — Achieves dimension-free O(log(m) log(m/δ)/ε²) copy complexity via pretty good measurements and Sion's minimax theorem, isolating the PGM Decay Conjecture as the obstruction to removing the extra log m factor.

Dimension-dependent bounds scaling with log d or poly(d), bounds with suboptimal ε^(−4) scaling, and single-copy or incoherent measurement restrictions do not resolve the general entangled copy complexity.

## Source

Sabee Grewal, Angelos Pelecanos, Jack Spilecki, Ewin Tang, John Wright · [Pretty good shadow tomography](<https://arxiv.org/pdf/2610.06781v1#page=3>) · arXiv 2610.06781v1 · Section 1, p. 3, and Section 2, Conjecture 2.1, pp. 8–11.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-670) · [All questions](../../../README.md)
