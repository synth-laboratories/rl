# Does the Maxmin value of a zero-sum Markov chain game with incomplete information on both sides equal cav_I vex_II of the non-revealing value?

FRL-654 · Revision 1 · Open question · Adapted from the formulation of 26 Oct 2012 · [FrontierRL](https://frontierrltheory.com/questions/frl-654.html)

Partial observability › Incomplete-information dynamic games · Two-sided Markov chain games · Uniform Maxmin characterization

In static-state two-player zero-sum repeated games with incomplete information on both sides, Aumann and Maschler proved the infinitely repeated Maxmin equals cav_I vex_II u. When private states evolve as independent Markov chains, Gensbittel and Renault proved the limit value exists via the Mertens–Zamir system, yet whether Maxmin equals cav_I vex_II v̂ remains open.

## Formulation

Consider a two-player zero-sum repeated Markov chain game with incomplete information on both sides: finite private state spaces K and L evolve independently according to known Markov transition matrices M and N with initial beliefs (p, q) in Δ(K) × Δ(L), finite action sets I and J are publicly observed, and stage payoffs depend on both private states and actions. Let v̂(p, q) denote the limit value of the auxiliary non-revealing dynamic game, and let Maxmin(p, q) be the highest long-run average payoff Player 1 can uniformly guarantee in the infinitely repeated game.

$$
\mathrm{Maxmin}(p, q) = \operatorname{cav}_I \operatorname{vex}_{II} \widehat{v}(p, q)\qquad \forall (p, q) \in \Delta(K) \times \Delta(L).
$$

Does the uniform Maxmin value of every zero-sum Markov chain game with incomplete information on both sides equal cav_I vex_II v̂(p, q) (equivalently, can Player 1 guarantee cav_I vex_II v̂ and Player 2 defend it uniformly across long horizons), and can the Lipschitz constant 3 used to prove uniform convergence of non-revealing values be tightened?

## What the evidence establishes

- **Gensbittel & Renault · 26 Oct 2012** · [Abstract, p. 1, and Section 1, p. 3, p. 3](<https://arxiv.org/pdf/1210.7221v1#page=3>) — Proves existence of the asymptotic limit value for zero-sum Markov chain games with incomplete information on both sides and characterizes it via the Mertens–Zamir system applied to v̂.
- **Gensbittel & Renault · 26 Oct 2012** · [Section 8, Open Questions, p. 36, p. 36](<https://arxiv.org/pdf/1210.7221v1#page=36>) — Explicitly leaves open whether the infinitely repeated Maxmin equals cav_I vex_II v̂ and whether Player 1 can uniformly guarantee this value when both players' Markov states evolve.
- **Cardozo · 17 Dec 2026** · [Related work and scope, p. 22, p. 22](<https://arxiv.org/pdf/2612.27766v1#page=22>) — Resolves uniform equilibrium payoffs for complete-information multiplayer absorbing games while underscoring how dynamic state transitions complicate uniform guarantees.

Static private states (M = I, N = I) were solved by Aumann and Maschler (1995), and one-sided Markov chain incomplete information (|L| = 1) was solved by Renault (2006). Complete-information absorbing games are a distinct setting.

## Source

Fabien Gensbittel, Jérôme Renault · [The value of Markov Chain Games with incomplete information on both sides](<https://arxiv.org/pdf/1210.7221v1#page=36>) · arXiv 1210.7221v1 · Section 8, Open Questions, p. 36.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-654) · [All questions](../../../README.md)
