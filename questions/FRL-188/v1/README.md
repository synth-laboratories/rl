# Must players take turns changing their top action in a stable cycle?

FRL-188 · Revision 1 · Conjecture · Posed 11 Feb 2026 · [FrontierRL](https://frontierrltheory.com/questions/frl-188.html)

Optimization › Game learning dynamics · Two-player normal-form games · Stable switching sequence

When self-play cycles instead of settling, its most favored action can change for one player at a time. Biggar and Papadimitriou conjecture that in a stable two-player cycle the switches always alternate between the players.

## Formulation

Take a finite two-player normal-form game with real payoffs and a periodic walk c in its preference graph. Use continuous-time best-response or replicator dynamics in accumulated payoff coordinates w. The sequence of play records the pure profile of score-maximizing actions on each positive-length interval between switches. Stability requires a nonempty open set of initial scores whose sequences follow c and whose normalized trajectories w/∥w∥ all have the same limit set. Each arc of the walk changes one player’s action. Let iₖ be that player on the k-th arc, including the arc back to the first profile.

$$
c\text{ stable}\quad\Longrightarrow\quad i_k\ne i_{k+1}\quad\text{for all }k\pmod{|c|}.
$$

The conjecture quantifies over every stable periodic walk in every finite two-player game. Alternation applies to switches of score-maximizing actions, including between successive laps. The two dynamics agree on stability in the sense specified here.

## What the evidence establishes

- **Biggar & Papadimitriou · 11 Feb 2026** · [Theorem 2.7, p. 10](<https://arxiv.org/pdf/2602.11315v1#page=10>) — The return matrix of a stable walk has a dominant real eigenvalue above one with a one-dimensional eigenspace and a compatible limiting path. Necessity allows zero limiting dwell times. The converse assumes positive dwell times.
- **Biggar & Papadimitriou · 11 Feb 2026** · [Theorem 3.1, p. 13](<https://arxiv.org/pdf/2602.11315v1#page=13>) — The same periodic walk satisfies the authors' stability notion under the best-response dynamic if and only if it does under the replicator dynamic.
- **Biggar & Papadimitriou · 11 Feb 2026** · [Theorem 4.1, p. 17](<https://arxiv.org/pdf/2602.11315v1#page=17>) — If a cycle itself is a sink equilibrium of the preference graph, the authors show that it is stable and that its edge faces form a replicator attractor.
- **Yuan & Sun · 19 Dec 2026** · [Theorem 4.1, with the six-cycle case in Section 4.1, p. 11](<https://hexagonmath.org/pdf/2612.04438v1#page=11>) — For strict three-by-three games, this preprint characterizes when the mixed-strategy faces belonging to a sink attract in terms of local sources. Its six-cycle calculation concerns a sink configuration.

The claim concerns the order of score-maximizing profiles and allows the dwell times to change on successive laps.

## Source

Oliver Biggar, Christos Papadimitriou · [Computing stable limit cycles of learning in games](<https://arxiv.org/pdf/2602.11315v1#page=19>) · arXiv 2602.11315v1 · Section 5, Structural properties of stable cycles, p. 19.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-188) · [All questions](../../../README.md)
