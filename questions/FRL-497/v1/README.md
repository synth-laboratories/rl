# Can a payoff threshold keep double oracle polynomial on game trees?

FRL-497 · Revision 1 · Open question · Posed 10 May 2024 · [FrontierRL](https://frontierrltheory.com/questions/frl-497.html)

Optimization › Game-theoretic learning · Zero-sum stochastic game trees · Worst-case outer rounds

The ordinary double-oracle method may repeatedly add strategies that provide little improvement. Does requiring a meaningful payoff gain prevent exponentially slow population growth on game trees?

## Formulation

In a finite two-player zero-sum stochastic game, each player observes a deterministic signal of the current nonterminal state and simultaneously chooses from a fixed finite nonempty action set. Only the terminal state pays, with opposite rational payoffs in [−1,1]. Each player maximizes expected payoff. Initial and transition laws are rational. Connect a chance root to each positive-mass initial state. For every joint action at each nonterminal state, draw one edge per positive-probability successor. Require the reachable multigraph to be a directed rooted tree, counting parallel edges separately. A pure policy maps the player’s observation history to an action, with arbitrary defaults on impossible histories. Each player independently draws one such policy from its mixture at the start. Let L be the length of the explicit finite game description, including states, action and observation maps, the initial law, transitions and terminal rewards. The pure-policy spaces are implicit. Start each player with one arbitrary pure policy. On a round compute one common exact mixed Nash equilibrium of the game restricted to the current policy populations. Compute any exact pure best response in the full game for each player and let gᵢ be its expected gain over that player’s current equilibrium payoff. For ε in (0,1), stop if max(g₁,g₂)≤ε. Otherwise simultaneously admit each player’s response if its gain is at least α=ε/2, retaining every previously admitted policy. Let τ be the first successful solving round and count the initial call as round 1. All choices of exact best responses and restricted equilibria are allowed.

$$
\exists C>0,\ p,q\ge0\quad\tau_\varepsilon\le C L^p(1/\varepsilon)^q
$$

Are there finite absolute constants C, p and q giving this bound for every game, starting pair, tolerance and legal selection? The threshold ε/2 and explicit game length fix a concrete case of the authors’ proposal to study α-double oracle on zero-sum tree-form games. The count concerns outer solving rounds with exact restricted equilibrium and best-response oracle access.

## What the evidence establishes

- **McAleer et al. · Dec 2021** · [Propositions 2–3, p. 6](<https://papers.nips.cc/paper/2021/file/c2e06e9a80370952f6ec5463c77cbace-Paper.pdf#page=6>) — The local-information-state-action variant XDO has an expansion-count bound given by the sum of information-state counts. Ordinary normal-form double oracle has the pure-strategy count as a general bound.
- **Zhang & Sandholm · Aug 2024** · [Theorem 3.5, and discussion in Section 4.2 on p. 7, p. 6](<https://ijcai.org/proceedings/2024/0336.pdf#page=6>) — Ordinary double oracle can take exponentially many rounds on small zero-sum fully observable game trees under adversarial selections. The source points out that adding only positive-gain strategies prevents this particular construction.
- **Tang et al. · Aug 2026** · [Table 1 p. 3 and Proposition 15 p. 17, p. 3](<https://www.jmlr.org/papers/volume27/24-0652/24-0652.pdf#page=3>) — Adaptive Double Oracle gives polynomial sample complexity using local information-state action sets and adapted regret-minimization schedules. Its guarantee concerns a different restriction scheme and inner updates.
- **Bošanský et al. · Dec 2014** · [Section 3.4.1 and Section 4, p. 11](<https://www.cs.utep.edu/kiekintveld/papers/2014/bklp_double_oracle.pdf#page=11>) — An earlier sequence-form double oracle for zero-sum perfect-recall extensive-form games restricts and admits action sequences rather than full pure policies. It identifies the potential cost of normal-form policy admission.

This procedure admits entire pure policies on a genuine reachable game tree. Information-state-action restriction, compact state DAGs whose tree unfolding is exponential, changing inner regret-minimization schedules or perturbing the exact best responses change the scope.

## Source

Brian Hu Zhang, Tuomas Sandholm · [Exponential Lower Bounds on the Double Oracle Algorithm in Zero-Sum Games](<https://ijcai.org/proceedings/2024/0336.pdf#page=7>) · IJCAI 2024 · Section 5, second question, with thresholded double oracle in Section 4.2, p. 7.

[Original formulation · May 2024 preprint, p. 7](<https://arxiv.org/pdf/2405.06797v1#page=7>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-497) · [All questions](../../../README.md)
