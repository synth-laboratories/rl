# How large must a group be to expose a failure of synchronization?

FRL-170 · Revision 1 · Conjecture · Posed 10 Feb 2026 · [FrontierRL](https://frontierrltheory.com/questions/frl-170.html)

Planning › Population control · Independent token dynamics · Failure cutoff

One controller broadcasts an action to many agents and tries to gather them in a target set at the same time. If this becomes impossible for large enough groups, how large must the first failing group be?

## Formulation

Start n tokens at the same designated state i of a known finite MDP M with m states and target set F. At each round the controller observes the current state of every token and broadcasts one common action. Conditional on that action and their current states, the tokens move independently according to M. The controller wins if, with probability one, every token is in F at the same finite time. Let N(M,i,F) be the smallest positive n for which no policy wins, or ∞ if there is no such n. For almost-sure synchronization the positive transition supports suffice.

$$
N(M,i,F)<\infty\quad\Longrightarrow\quad N(M,i,F)\le 2^{2^{p(m)}}
$$

Is there a single polynomial p that gives this bound for every MDP, start state, and target set with a finite cutoff? This states the authors’ doubly exponential conjecture as a uniform bound in the number of states per token.

## What the evidence establishes

- **Gimbert et al. · 1 Jul 2026** · [Section 7.2, final paragraph, p. 17](<https://drops.dagstuhl.de/storage/00lipics/lipics-vol374-icalp2026/LIPIcs.ICALP.2026.180/LIPIcs.ICALP.2026.180.pdf#page=17>) — An example with 2k+6 states has a cutoff between 2^(2^k) and 2^(2^k)+k.
- **Gimbert et al. · 1 Jul 2026** · [Theorem 9, p. 7](<https://drops.dagstuhl.de/storage/00lipics/lipics-vol374-icalp2026/LIPIcs.ICALP.2026.180/LIPIcs.ICALP.2026.180.pdf#page=7>) — Deciding whether all population sizes can be controlled is EXPTIME-complete.
- **Colcombet et al. · 24 Nov 2021** · [Section 2, discussion after Example 2.5, p. 5](<https://lmcs.episciences.org/8748/pdf#page=5>) — For random population control with a single target state, earlier work gave a non-elementary upper bound on the first failing population and recorded a doubly exponential lower bound.
- **Bertrand et al. · 29 Jul 2019** · [Theorem 2.7, p. 8](<https://lmcs.episciences.org/5647/pdf#page=8>) — For adversarial token movement, the cutoff is at most 2^(2^O(m^4)) and some instances have a doubly exponential cutoff.

The question measures population size. Bounding the number of rounds to synchronize a population is a different objective.

## Source

Hugo Gimbert, Corto Mascle, Patrick Totzke · [Optimally Controlling a Random Population](<https://drops.dagstuhl.de/storage/00lipics/lipics-vol374-icalp2026/LIPIcs.ICALP.2026.180/LIPIcs.ICALP.2026.180.pdf#page=18>) · ICALP 2026 · Section 8, final paragraph, p. 18.

[Explicit double-exponential conjecture · February 2026 preprint, p. 13](<https://arxiv.org/pdf/2411.15181v4#page=13>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-170) · [All questions](../../../README.md)
