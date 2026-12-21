# Does convergence of game values let players earn their payoff steadily?

FRL-132 · Revision 1 · Conjecture · Posed Oct 2009 · [FrontierRL](https://frontierrltheory.com/questions/frl-132.html)

Planning › Long-horizon games · Zero-sum repeated game · Expected payoff prefixes

Two near-optimal players can earn very different amounts early and late in a game. The conjecture asks when they can choose near-optimal strategies that make expected rewards accumulate steadily.

## Formulation

Consider a two-player zero-sum repeated game with bounded stage payoff f_m and initial state s in its recursive representation. The n-stage game uses the average of the first n payoffs and has value v_n(s). Assume v_n converges uniformly over the initial states to v. Given positive ε, ask for a horizon threshold that works for every s. For each n beyond the threshold and each s, the players may choose a pair (σ_n, τ_n) of ε-optimal strategies for the n-stage game from s. Each strategy must secure its side of v_n(s) to within ε against arbitrary opposing play. The same pair must satisfy the displayed bound at every t in [0,1].

$$
\sup_{0\le t\le1}\left|\frac1n\mathbb E^s_{\sigma_n,\tau_n}\sum_{m=1}^{\lfloor tn\rfloor} f_m-t v(s)\right|\le 3\varepsilon
$$

The displayed error is for the expected prefix payoff divided by the full horizon, compared with the share t of the limiting value. The pair may depend on the horizon and the initial state. The error tolerance and horizon threshold must work for every initial state.

## What the evidence establishes

- **Ragel & Ziliotto · 28 Nov 2024** · [Theorem 1.8 and Section 1.3, p. 5](<https://arxiv.org/pdf/2409.05683v2#page=5>) — For finite state and action sets, a pair of stage- and state-dependent Markov strategies can attain asymptotic optimality and the constant-payoff property. In games with a uniform strategic value, one pair of history-dependent strategies works across long horizons.
- **Sorin et al. · 17 Jun 2010** · [Theorem 1.1 and its proof in Section 3, p. 3](<https://perso.imj-prg.fr/sylvain-sorin/wp-content/uploads/sorin-pub/Asymptotic%20properties%20of%20optimal%20trajectories%20in%20dynamic%20programming.pdf#page=3>) — With only one decision-maker, uniform convergence of the values implies the corresponding prefix bound for every sufficiently long near-optimal trajectory.
- **Catoni et al. · 1 Dec 2020** · [Theorem 2.3, p. 5](<https://ocatoni.perso.math.cnrs.fr/AIHP1911-019R2A0-1.pdf#page=5>) — For finite games evaluated by geometric discounting, every pair of exact discounted optima has an approximately linear expected cumulative payoff in the clock defined by the discount weights.
- **Sorin et al. · 17 Jun 2010** · [Section 5.3, counterexample continued on p. 7, p. 6](<https://perso.imj-prg.fr/sylvain-sorin/wp-content/uploads/sorin-pub/Asymptotic%20properties%20of%20optimal%20trajectories%20in%20dynamic%20programming.pdf#page=6>) — A regular two-player example admits optimal plays with large prefix deviations. Uniform convergence alone cannot control every optimal pair.

The conjecture uses equal stage weights and asks for one good strategy pair covering all prefixes of a given finite horizon.

## Source

Sylvain Sorin, Xavier Venel, Guillaume Vigeral · [Asymptotic Properties of Optimal Trajectories in Dynamic Programming](<https://perso.imj-prg.fr/sylvain-sorin/wp-content/uploads/sorin-pub/Asymptotic%20properties%20of%20optimal%20trajectories%20in%20dynamic%20programming.pdf#page=8>) · Sankhya A 72, author-hosted journal PDF · Section 5.4, first conjecture, beginning on p. 7, p. 8.

[October 2009 author manuscript, p. 5](<https://perso.imj-prg.fr/sylvain-sorin/wp-content/uploads/sorin-pub/svv1.pdf#page=5>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-132) · [All questions](../../../README.md)
