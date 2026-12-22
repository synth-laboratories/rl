# Can good-for-MDP Büchi automata be minimized in polynomial space?

FRL-416 · Revision 1 · Open question · Posed 24 Aug 2026 · [FrontierRL](https://frontierrltheory.com/questions/frl-416.html)

Planning › Temporal-goal memory · Finite labeled MDPs · Decision complexity

A finite automaton can provide the memory a Markov decision process controller needs for a temporal goal. How difficult is it to find a smallest automaton that preserves optimal satisfaction probabilities in every stochastic environment?

## Formulation

Given an explicit, complete nondeterministic Büchi word automaton A promised good for MDPs (GFM), and a positive integer k, use the state-based Büchi convention of the original minimization hardness result. A word belongs to L(A) if some run from the initial automaton state visits accepting states infinitely often. For every finite state-labeled MDP with a specified initial state, GFM means that the supremum success probability over MDP policies equals the supremum Büchi acceptance probability over product policies. A product policy sees both states and selects both the MDP action and an automaton successor allowed by the current label before the next MDP state is sampled. The replacement B must be complete, GFM and over the same alphabet, with L(B)=L(A).

$$
\exists B\;[\mathrm{GFM}(B)\land L(B)=L(A)\land |Q_B|\le k]
$$

Given a GFM input automaton A, can existence of a replacement satisfying the display be decided in deterministic polynomial space? The complete state-based convention follows the original minimization-hardness theorem. The input bound k can be capped at the size of A. Both language equivalence and GFMness are exact.

## What the evidence establishes

- **Schewe et al. · 31 Aug 2026** · [Theorem 3.8, p. 11](<https://arxiv.org/pdf/2202.07629v5#page=11>) — For complete automata with state-based Büchi acceptance, deciding whether a given GFM automaton has a language-equivalent GFM automaton with at most k states is PSPACE-hard, even at k=2.
- **Li et al. · 24 Aug 2026** · [Theorem 10 and the minimization paragraph after it, p. 13](<https://drops.dagstuhl.de/storage/00lipics/lipics-vol391-concur2026/LIPIcs.CONCUR.2026.3/LIPIcs.CONCUR.2026.3.pdf#page=13>) — Enumerating candidate automata and checking language equivalence and GFM status gives an EXPTIME upper bound. A polynomial-space test for GFM status would also give a polynomial-space minimization algorithm.
- **Weinhuber et al. · 15 Nov 2025** · [Theorem 4, p. 5](<https://arxiv.org/pdf/2511.09073v2#page=5>) — A polynomial-time reduction preserves optimal temporal-goal probability using a probabilistic automaton over an expanded alphabet and modified MDP actions.

The target is the smallest equivalent complete GFM automaton, with state-based Büchi acceptance over the original alphabet. Allowing probabilistic automata and an expanded MDP action space changes the minimization problem.

## Source

Yong Li, Soumyajit Paul, Sven Schewe, Qiyi Tang · [Word Automata with Limited Nondeterminism](<https://drops.dagstuhl.de/storage/00lipics/lipics-vol391-concur2026/LIPIcs.CONCUR.2026.3/LIPIcs.CONCUR.2026.3.pdf#page=13>) · CONCUR 2026 · Section 5, minimisation paragraph following Theorem 10, p. 13.

[Earlier minimization problem and hardness theorem · 2022 preprint, p. 8](<https://arxiv.org/pdf/2202.07629v2#page=8>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-416) · [All questions](../../../README.md)
