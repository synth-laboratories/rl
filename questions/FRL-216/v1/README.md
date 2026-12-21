# Does visit-based exploration approach equilibrium in zero-sum games?

FRL-216 · Revision 1 · Open question · Posed 3 Dec 2026 · [FrontierRL](https://frontierrltheory.com/questions/frl-216.html)

Learning theory › Independent Q-learning · Discounted zero-sum self-play · Last-policy Nash gap

A local Q-learning rule explores more when its current policy predicts fewer visits to a state. Does the same rule approach arbitrarily accurate Nash equilibria when the players’ objectives oppose each other?

## Formulation

Take a finite two-player discounted Markov game with unknown transitions and deterministic rewards r₁ in [0,1] and r₂=1−r₁. Some stationary joint policy induces an irreducible, aperiodic state chain. Both players run Ünlü, Bitar and Parise’s Algorithm 1 from its allowed initialization, using Assumption 2’s shared two-timescale sequences evaluated at local visit counts. Each sees the public state and its own action and reward. It updates its local continuation and visitation estimates at the visited pair by the policy-expectation TD rules. At the visited state it moves its policy toward the softmax of its previous Q-values with temperature τ/D̂, where D̂ estimates the discounted visits to that state summed over all initial states. Fix τ during each run.

$$
\forall\varepsilon>0\ \exists\tau_0>0\ \forall\tau\in(0,\tau_0]:\quad\Pr\!\left(\limsup_{k\to\infty}\operatorname{Gap}(\pi_k)\le\varepsilon\right)=1
$$

Gap is the largest discounted gain from switching one player to any stationary policy, over players and all initial states. Can a sufficiently small positive fixed τ make the limiting gap of the last joint policy arbitrarily small in each game? The authors ask how this rule converges in zero-sum games. The displayed approximation test spells out one qualitative convergence target for that question.

## What the evidence establishes

- **Ünlü et al. · 3 Dec 2026** · [Theorem 1, p. 8](<https://arxiv.org/pdf/2612.06568v1#page=8>) — In Markov potential games, the same rule’s limiting Nash gap is at most τ times the largest log action count divided by one minus the discount.
- **Sayin et al. · Dec 2021** · [Theorem 1, with Table 1 on p. 6, p. 8](<https://proceedings.neurips.cc/paper/2021/file/985e9a46e10005356bbaf194249f6856-Paper.pdf#page=8>) — A different payoff-only two-timescale rule brings weighted average policies to approximate or exact equilibria, depending on its temperature schedule. It updates a separate continuation-value estimate on the slower timescale.
- **Chen et al. · 25 Jun 2026** · [Algorithm 4 and Theorem 3.5, p. 13](<https://arxiv.org/pdf/2409.01447v3#page=13>) — A synchronized outer value update and an inner loop with uniform exploration give an ε-small expected last-policy Nash gap in order ε⁻⁸ samples up to logarithms under the paper’s mixing conditions.

Both players follow the same specified rule. The target measures their current policies from every initial state.

## Source

Onur Ünlü, Eilyan Bitar, Francesca Parise · [Decentralized Q-Learning in Markov Potential Games](<https://arxiv.org/pdf/2612.06568v1#page=11>) · NeurIPS 2026, arXiv 2612.06568v1 · Section 6, conclusion, zero-sum extension, p. 11.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-216) · [All questions](../../../README.md)
