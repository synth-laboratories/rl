# Does every finite three-player stochastic game with two non-absorbing states admit a uniform equilibrium?

FRL-596 · Revision 1 · Open question · Adapted from the formulation of 17 Dec 2026 · [FrontierRL](https://frontierrltheory.com/questions/frl-596.html)

Planning › Stochastic games · Three-player finite states · Uniform ε-equilibrium

Uniform equilibrium exists for every two-player finite stochastic game and, following late 2026 results, for every finite multiplayer absorbing game with one non-absorbing state. Does it always exist once a three-player game has at least two non-absorbing states?

## Formulation

Let Γ=(N,S,(Aᵢ),r,q) be a finite stochastic game with three players N={1,2,3}, finite state space S containing at least two non-absorbing states, finite action sets Aᵢ, bounded stage payoffs rᵢ:S×A→ℝ, and transition kernel q:S×A→Δ(S). At each stage t≥1 players observe the state and realized actions and choose actions using behavioral strategies σ=(σ₁,σ₂,σ₃). Write γ_T^i(s₁;σ) for player i's expected T-stage average payoff starting from s₁.

$$
\exists T_0\in\mathbb{N}\ \forall T\ge T_0\ \forall i,s_1,\tau_i:\quad \gamma_T^i(s_1;\tau_i,\sigma_{-i})\le \gamma_T^i(s_1;\sigma)+\varepsilon.
$$

Does every finite three-player stochastic game Γ with at least two non-absorbing states admit a behavioral strategy profile σ satisfying the displayed uniform ε-equilibrium inequality for every positive ε?

## What the evidence establishes

- **Cardozo · 17 Dec 2026** · [Abstract, p. 1, and Related work and scope, p. 22, p. 1](<https://arxiv.org/pdf/2612.27766v1#page=1>) — Establishes uniform equilibrium payoffs for absorbing games with any finite number of players (one non-absorbing state), leaving finite multiplayer stochastic games with two or more non-absorbing states open.

The question concerns public-monitoring finite stochastic games with Cesàro average payoffs and behavioral strategies. Games with at most one non-absorbing state (absorbing and quitting games) and all two-player finite stochastic games are already settled affirmatively.

## Source

Marcos Cardozo · [Uniform equilibrium in absorbing games with finitely many players](<https://arxiv.org/pdf/2612.27766v1#page=22>) · arXiv 2612.27766v1 · Section 1, p. 1, and Related work and scope, p. 22.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-596) · [All questions](../../../README.md)
