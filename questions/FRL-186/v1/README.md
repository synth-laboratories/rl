# Do reachability games admit pure memoryless subgame-perfect equilibria?

FRL-186 · Revision 1 · Open question · Posed 8 Jul 2026 · [FrontierRL](https://frontierrltheory.com/questions/frl-186.html)

Planning › Equilibrium strategy memory · Deterministic graph games · Strategy existence

Randomized strategies that use only the current position can keep players from wanting to deviate. Can deterministic strategies do the same when every player only wants to reach its own target?

## Formulation

Play on a finite directed graph with at least one outgoing edge at every vertex. The current vertex is publicly observed and its owner chooses the successor. Each player i has a target set and receives one if the infinite play ever visits it, and zero otherwise. Fix a starting vertex. A pure memoryless strategy chooses a single outgoing edge at each vertex the player owns. After every legal finite history from the start, the profile’s continuation must be a Nash equilibrium in the subgame. Target visits in the prefix still count, including for histories that the proposed profile would never produce.

$$
\exists\sigma\text{ positional}:\quad\forall h,i,\tau_i,\quad u_i(h;\sigma)\ge u_i(h;\tau_i,\sigma_{-i})
$$

For every such game and every specified starting vertex, does a pure memoryless profile satisfying this condition exist? Here h ranges over all legal histories from that vertex and uᵢ is the probability of reaching player i’s target on the complete play. A unilateral deviation may use history and randomization.

## What the evidence establishes

- **Alluwaym et al. · 21 Aug 2026** · [Theorem 7, p. 12](<https://drops.dagstuhl.de/storage/00lipics/lipics-vol386-mfcs2026/LIPIcs.MFCS.2026.85/LIPIcs.MFCS.2026.85.pdf#page=12>) — A randomized memoryless profile can be subgame-perfect from every vertex and gives each player a zero-or-one reachability probability from each vertex.
- **Alluwaym et al. · 21 Aug 2026** · [Theorem 10, p. 14](<https://drops.dagstuhl.de/storage/00lipics/lipics-vol386-mfcs2026/LIPIcs.MFCS.2026.85/LIPIcs.MFCS.2026.85.pdf#page=14>) — For reachability and safety objectives with all target and unsafe vertices absorbing, a pure memoryless profile can be subgame-perfect from every vertex.
- **Alluwaym et al. · 21 Aug 2026** · [Theorem 2, p. 7](<https://drops.dagstuhl.de/storage/00lipics/lipics-vol386-mfcs2026/LIPIcs.MFCS.2026.85/LIPIcs.MFCS.2026.85.pdf#page=7>) — Mixing reachability and safety players permits games with no pure memoryless subgame-perfect equilibrium.
- **Brihaye et al. · Aug 2021** · [Theorem 36, p. 25](<https://orbi.umons.ac.be/bitstream/20.500.12907/17822/1/RP19__VersionLongue.pdf#page=25>) — Every qualitative reachability game with a specified start has a pure subgame-perfect equilibrium when history is available to its strategies.

Every player has a qualitative reachability objective and the game has no chance moves.

## Source

Mona Alluwaym, James C. A. Main, Sven Schewe · [Simple Nash Equilibria for Qualitative Multiplayer Games](<https://drops.dagstuhl.de/storage/00lipics/lipics-vol386-mfcs2026/LIPIcs.MFCS.2026.85/LIPIcs.MFCS.2026.85.pdf#page=14>) · MFCS 2026 · Section 5, Conclusion, p. 14.

[Original formulation · July 2026 preprint, p. 15](<https://arxiv.org/pdf/2607.07151v1#page=15>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-186) · [All questions](../../../README.md)
