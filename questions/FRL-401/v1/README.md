# Can graph preprocessing guarantee subexponential value iteration in MDPs?

FRL-401 · Revision 1 · Open question · Posed 1 May 2025 · [FrontierRL](https://frontierrltheory.com/questions/frl-401.html)

Planning › Dynamic programming · Known finite MDP · Bellman update count

Ordinary value iteration may take exponentially many local backups to resolve optimal goal-reaching values. For a Markov chain, strategically choosing states at which to guess values and then verifying the guesses speeds this up.

## Formulation

Take a known MDP with n vertices partitioned into controlled and probabilistic vertices. At a controlled vertex the agent chooses an outgoing neighbor, and at a probabilistic vertex the next state follows its specified transition law. The payoff is the weight in [0,1] of the first absorbing target reached, or zero if none is reached. Work on the reduced graph after collapsing maximal end components, fixing all targets and unreachable states at their known values so the Bellman fixed point is unique. A local Bellman update takes the maximum of successor values at a controlled vertex or the probability-weighted average at a probabilistic vertex. The goal is to approximate the optimal value at every state with absolute error at most ε.

$$
T_{\rm pre}=\operatorname{poly}(n),\quad N_{\rm Bellman}=2^{o(n)},\quad\|\hat v-v^*\|_\infty\le\varepsilon
$$

For every fixed accuracy ε in (0,1) and lower bound p_min in (0,1] on the positive transition probabilities, is there a deterministic value-iteration procedure with polynomial-time, linear-space preprocessing that uses only the graph, vertex types and target set? The required number of local Bellman updates in the subsequent numerical phase is uniformly subexponential in n. Fixing ε and p_min makes the numerical convention explicit. As in the source, the numerical phase may maintain intervals, guess state values, reduce to new boundary-value problems and verify guesses via Bellman updates, with ordinary comparisons and bookkeeping.

## What the evidence establishes

- **Chatterjee et al. · 1 May 2025** · [Theorem 1, p. 7](<https://link.springer.com/content/pdf/10.1007/978-3-031-90653-4_11.pdf#page=7>) — For Markov chains, almost-linear graph preprocessing yields at most (n log(w_max/ε)/p_min) raised to O(√n) local Bellman updates. With fixed positive p_min and fixed accuracy this is subexponential in n.
- **Chatterjee et al. · 1 May 2025** · [Lemma 9 and Remark 3, p. 13](<https://link.springer.com/content/pdf/10.1007/978-3-031-90653-4_11.pdf#page=13>) — For MDPs, tighter convergence depends on levels under an optimal strategy. The proposed analogous bound on preprocessing and Bellman updates needs the optimal strategy or nondeterministic selection of guessed states.
- **Haddad & Monmege · Jul 2014** · [Theorem 19, p. 18](<https://lsv.ens-paris-saclay.fr/Publis/RAPPORTS_LSV/PDF/rr-lsv-2014-07.pdf#page=18>) — Interval value iteration for reduced reachability MDPs has a geometric convergence bound governed by the smallest positive transition probability and the number of levels, a bound which can grow exponentially in the latter.

General numerical solvers such as linear programming already solve the value problem in polynomial time. A solution here must obtain the answer by the local Bellman and guessing procedure described above, with no separate value or optimal-policy oracle.

## Source

Krishnendu Chatterjee, Mahdi JafariRaviz, Raimundo Saona, Jakub Svoboda · [Value Iteration with Guessing for Markov Chains and Markov Decision Processes](<https://link.springer.com/content/pdf/10.1007/978-3-031-90653-4_11.pdf#page=13>) · TACAS 2025 · Section 4, Remark 3; Section 2, Break Exponential Barrier, p. 13.

[Extended preprint · May 2025, p. 13](<https://arxiv.org/pdf/2505.06769v1#page=13>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-401) · [All questions](../../../README.md)
