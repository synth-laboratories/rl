# Do TD-learned features converge to the leading transition subspace?

FRL-454 · Revision 1 · Open question · Posed 16 Jun 2023 · [FrontierRL](https://frontierrltheory.com/questions/frl-454.html)

Representation learning › TD spectral representations · Finite Markov process · Subspace convergence

Auxiliary temporal-difference predictions can teach an agent state features before it knows its eventual reward. Is the subspace recovered by this learning process determined by the leading eigenvectors of the dynamics?

## Formulation

Take a finite Markov reward process with n states, row-stochastic transition matrix P, discount γ in (0,1), uniform state weighting Ξ=I/n and identity auxiliary cumulants G=Iₙ. Suppose P is diagonalizable over the reals with eigenvalues λ₁≥⋯≥λₙ and a strict gap between λ_d and λ_{d+1}, where 1≤d≤n−1. Set L=I−γP. Assume ΦᵀΞLΦ is invertible for every full-column-rank n-by-d matrix Φ, as in Assumption 1. Use the exact least-squares TD head W(Φ)=(ΦᵀΞLΦ)⁻¹ΦᵀΞ and continuous-time feature update dΦ/dt=−2Ξ(LΦW(Φ)−Iₙ)W(Φ)ᵀ. Let U be the span of the leading d right eigenvectors of P, and Π_E denote the Euclidean orthogonal projector onto subspace E.

$$
\lim_{t\to\infty}\|\Pi_{\operatorname{col}(\Phi(t))}-\Pi_U\|_{\rm op}=0
$$

For every model in the setup, does the solution from Lebesgue-almost-every full-column-rank initial Φ exist and retain rank for all t≥0 and satisfy this limit? The introduction describes convergence when a top-d real invariant subspace exists. The discussion following Theorem 1 identifies a convergence-or-divergence question beyond its instability theorem. The projector limit, initialization convention and strict real-gap case make the suggested affirmative convergence statement precise.

## What the evidence establishes

- **Lan et al. · Jul 2023** · [Lemma 1, Corollary 1 and Theorem 1 on p. 4; Appendix C on pp. 17–20, p. 4](<https://proceedings.mlr.press/v202/le-lan23a/le-lan23a.pdf#page=4>) — The full-rank stationary representations correspond to invariant subspaces. Theorem 1 establishes instability for nonleading equilibria whose columns are transition eigenvectors. Global behavior of the trajectories is outside that theorem.
- **Tang & Munos · Jul 2023** · [Eq. (9), Lemma 7 on p. 5; Theorem 8 and Corollary 9 on p. 6, p. 5](<https://proceedings.mlr.press/v202/tang23g/tang23g.pdf#page=5>) — A closely related two-timescale TD analysis preserves the feature Gram matrix along trajectories. For symmetric transitions and identity reward covariance it exhibits a spectral trace objective that improves away from equilibrium. Its symmetric-case analysis leaves the general real-diagonalizable convergence question.
- **Lyle et al. · Apr 2021** · [Theorem 4.3 and Corollary 4.4, p. 6](<https://proceedings.mlr.press/v130/lyle21a/lyle21a.pdf#page=6>) — With fixed random prediction heads, a many-task limit has a limiting feature distribution whose covariance is expressed through the resolvent. The evolving representation with an adapting exact LSTD head has a different update.
- **Tsuzuki & Ohki · 6 Nov 2025** · [Theorem 12, Eq. (9) on p. 6 and assumptions of Eq. (1) on p. 1, p. 7](<https://arxiv.org/pdf/2510.00801v2#page=7>) — For the standard Oja flow with an orthonormal initial frame, a non-symmetric matrix can yield exponential convergence to the leading invariant subspace under a spectral gap and a full-rank leading-coordinate block. Its proof tracks a fixed linear matrix evolution. The TD update has a state-dependent LSTD head.

A fixed output head, symmetric-only matrix, complex spectrum with no real leading subspace, or the stochastic finite-step TD recursion changes the mathematical problem.

## Source

Charline Le Lan, Stephen Tu, Mark Rowland, Anna Harutyunyan, Rishabh Agarwal, Marc G. Bellemare, Will Dabney · [Bootstrapped Representations in Reinforcement Learning](<https://proceedings.mlr.press/v202/le-lan23a/le-lan23a.pdf#page=4>) · ICML 2023, PMLR 202 · Section 3, Eq. (2), Assumption 1 and discussion after Theorem 1, pp. 4–5; introduction, p. 2, p. 4.

[Original formulation · June 16, 2023 preprint, p. 4](<https://arxiv.org/pdf/2306.10171v1#page=4>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-454) · [All questions](../../../README.md)
