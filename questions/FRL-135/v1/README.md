# Can a planner efficiently decide whether every passage can be crossed on one trip?

FRL-135 · Revision 1 · Open question · Posed 16 Mar 2022 · [FrontierRL](https://frontierrltheory.com/questions/frl-135.html)

Planning › Combinatorial motion planning · Stateful passages · Decision complexity

A player explores a network of passages that change their permitted crossings after use. Can an algorithm decide efficiently whether the player can cross every passage at least once?

## Formulation

Fix a rule G with one passage, two ports, and finitely many local states. Each listed transition crosses to the opposite port, takes the passage to a specified new local state, and leaves the states of the other passages unchanged. The directed graph of local state transitions is acyclic. An input specifies copies of G with initial states, an undirected connection graph on their ports, and a starting port. One player can move freely along connection edges or choose an enabled passage transition. The goal is to cross every copy at least once and stop at any port.

$$
\forall G\text{ one-tunnel DAG},\quad\text{Universal Traversal}(G)\in\mathrm{P}
$$

For every fixed one-passage rule G, is this decision problem solvable in time polynomial in the network size? The authors also ask whether there is a fixed rule for which the problem is NP-complete.

## What the evidence establishes

- **Ani et al. · 5 Jul 2023** · [Lemma 3.2, p. 8](<https://link.springer.com/content/pdf/10.1007/s00453-023-01140-0.pdf#page=8>) — The problem is polynomial-time for single-use passages, with one-way and two-way passages allowed together. Their routing problem is an Euler path problem in a mixed graph.
- **Ani et al. · 5 Jul 2023** · [Theorem 3.6, p. 9](<https://link.springer.com/content/pdf/10.1007/s00453-023-01140-0.pdf#page=9>) — The problem is NP-complete for an acyclic rule with a state from which at least two distinct tunnels can each be made traversable.
- **Demaine et al. · Jan 2020** · [Theorem 22, p. 29](<https://drops.dagstuhl.de/storage/00lipics/lipics-vol151-itcs2020/LIPIcs.ITCS.2020.62/LIPIcs.ITCS.2020.62.pdf#page=29>) — Plain start-to-target reachability is in nondeterministic logarithmic space for every one-tunnel acyclic gadget, since each hardness condition requires two different tunnels.

Adding a required final port, allowing a cycle in the local rule, or using multiple tunnels per copy changes the decision problem.

## Source

Joshua Ani, Erik D. Demaine, Yevhenii Diomidov, Dylan Hendrickson, Jayson Lynch · [Traversability, Reconfiguration, and Reachability in the Gadget Framework](<https://link.springer.com/content/pdf/10.1007/s00453-023-01140-0.pdf#page=8>) · Algorithmica 85 · Section 3.1, Problem 3.3, p. 8.

[Original question · WALCOM 2022, p. 4](<https://erikdemaine.org/papers/GadgetsVictory_WALCOM2022/paper.pdf#page=4>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-135) · [All questions](../../../README.md)
