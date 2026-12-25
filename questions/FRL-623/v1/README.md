# Can Matrix Hedge achieve dimension-free second-order variance and quantum-quantile regret on the spectraplex?

FRL-623 · Revision 1 · Open question · Adapted from the formulation of Jul 2015 · [FrontierRL](https://frontierrltheory.com/questions/frl-623.html)

Learning theory › Matrix online learning · Spectraplex experts · Second-order quantile regret

Plain Matrix Hedge enjoys logarithmic dimension dependence O(√(T ln d)) over the d×d spectraplex, while vector Squint achieves second-order variance and quantile adaptivity. Can an algorithm on density matrices achieve both simultaneously without paying polynomial factors in d?

## Formulation

Let D_d = {W in S_+^d : tr(W) = 1} be the d×d spectraplex of symmetric positive semidefinite density matrices of unit trace. Over T rounds, the learner outputs W_t in D_d, an oblivious adversary reveals a symmetric loss matrix L_t with eigenvalues in [0, 1], and the learner suffers loss tr(W_t L_t). For any comparator U in D_d, let R_T(U) = ∑_{t=1}^T tr((W_t − U) L_t), let V_T(U) = ∑_{t=1}^T tr(U (tr(W_t L_t) I_d − L_t)²) be the second-order variance functional, and let D_vN(U || I_d/d) = tr(U(ln U + (ln d) I_d)) be the von Neumann relative entropy to the maximally mixed state.

$$
R_T(U) \le O\!\left(\sqrt{V_T(U)\bigl(D_{\mathrm{vN}}(U \| d^{-1}I_d) + \ln\ln T\bigr)} + D_{\mathrm{vN}}(U \| d^{-1}I_d) + \ln\ln T\right).
$$

Does there exist an online learning algorithm over D_d (ideally running in polynomial time per round) that simultaneously guarantees the displayed second-order and quantum-quantile regret bound for every comparator U in D_d and every loss sequence with 0 ⪯ L_t ⪯ I_d, or does non-commutativity force super-logarithmic dependence on the ambient dimension d?

## What the evidence establishes

- **Tsuda et al. · Jun 2005** · [Section 4, Matrix Exponentiated Gradient bounds, pp. 13–15, p. 15](<https://www.jmlr.org/papers/volume6/tsuda05a/tsuda05a.pdf#page=15>) — Establishes Matrix Exponentiated Gradient on the spectraplex using the Golden–Thompson inequality, achieving O(√(T ln d)) worst-case regret with fixed step size.
- **Koolen & Erven · Jul 2015** · [Theorem 8 and Section 5, p. 12, p. 12](<https://proceedings.mlr.press/v40/Koolen15a.pdf#page=12>) — Solves second-order quantile regret for vector experts via Squint and notes that extending learning-rate aggregation beyond vector spaces incurs ambient dimension penalties.
- **Kotłowski & Neu · Jun 2019** · [Section 5, Discussion, p. 11, p. 11](<https://proceedings.mlr.press/v99/kotlowski19a/kotlowski19a.pdf#page=11>) — Develops matrix mirror-descent methods for bandit PCA on Hermitian density matrices while leaving tight adaptive variance-dependent matrix bounds open.

The bound must hold simultaneously for all U in D_d without prior knowledge of V_T(U) or the rank of U, and the learning-rate aggregation overhead must scale at most logarithmically in d rather than linearly in d. Commuting diagonal loss matrices reduce to the solved vector Squint setting.

## Source

Wouter M. Koolen, Tim van Erven · [Second-order Quantile Methods for Experts and Combinatorial Games](<https://proceedings.mlr.press/v40/Koolen15a.pdf#page=12>) · COLT 2015 · PMLR 40 · Section 5, Conclusion and Future Work, p. 12.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-623) · [All questions](../../../README.md)
