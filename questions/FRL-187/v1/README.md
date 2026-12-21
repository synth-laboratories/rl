# How hard is it to combine safety and reachability goals?

FRL-187 · Revision 1 · Open question · Posed 13 Feb 2026 · [FrontierRL](https://frontierrltheory.com/questions/frl-187.html)

Planning › Stochastic-game strategies · Turn-based games · Decision complexity

A controller may need to reach a region with certainty in some cases and keep a positive chance of staying safe in others. How hard is it to decide whether one strategy meets a Boolean combination of these requirements?

## Formulation

Take a finite turn-based stochastic game, a start state and two players. At a player state its owner chooses a successor, and at a chance state the successor is drawn from a rational distribution. Both players observe the full state history and may randomize. The query φ is an explicit formula using AND and OR over four atom types, given by combining reachability or safety with probability one or positive probability. Reachability visits a given set at least once. Safety stays in a given set forever. For a pair of strategies, each atom tests its own event probability from the start, and the query combines those truth values.

$$
\{(G,s_0,\varphi):\exists\sigma\,\forall\tau,\;(\sigma,\tau)\models_{G,s_0}\varphi\}\in\mathsf{NEXPTIME}
$$

Is this decision problem in NEXPTIME when the input may use all four atom types? Player 1 needs a single history-dependent randomized strategy that satisfies the query against every strategy of player 2. Input size uses an explicit game and formula with rational probabilities written in binary.

## What the evidence establishes

- **Graf et al. · 13 Feb 2026** · [Theorem 13, p. 8](<https://arxiv.org/pdf/2602.12927v1#page=8>) — The three-atom fragment omitting positive-probability safety is NEXPTIME-complete. A winning strategy can be chosen to use at most exponentially many memory states and uniform choices on its action supports.
- **Graf et al. · 13 Feb 2026** · [Theorem 10, p. 6](<https://arxiv.org/pdf/2602.12927v1#page=6>) — A lower bound of NEXPTIME-hardness already holds for formulas mixing probability-one and positive-probability reachability.
- **Graf et al. · 13 Feb 2026** · [Theorem 1, p. 3](<https://arxiv.org/pdf/2602.12927v1#page=3>) — Conjunctions using all four atom types are PSPACE-complete. Positive Boolean combinations using probability-one atoms alone are PSPACE-complete too.
- **Winkler & Weininger · 17 Sept 2021** · [Lemma 2 and Lemma 9 on p. 10, p. 7](<https://arxiv.org/pdf/2109.08317v1#page=7>) — Disjunctions of probability-one reachability and safety requirements can be decided in polynomial time. A winning strategy can be chosen memoryless and deterministic.

Each atom evaluates a probability under a strategy pair before the Boolean connectives combine their truth values.

## Source

Moritz Graf, Anthony Lin, Rupak Majumdar · [Solving Qualitative Multi-Objective Stochastic Games](<https://arxiv.org/pdf/2602.12927v1#page=8>) · arXiv 2602.12927v1 · Section 4.2, paragraph following Theorem 13, p. 8.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-187) · [All questions](../../../README.md)
