# Can a memoryless policy stay unbeaten across long goal deadlines?

FRL-414 · Revision 1 · Open question · Posed 13 Nov 2019 · [FrontierRL](https://frontierrltheory.com/questions/frl-414.html)

Planning › Long-horizon reachability · Known finite MDP · Eventual hitting probability

A goal-seeking agent might be evaluated at any sufficiently long deadline. Even when every action has a positive probability of reaching every state, it is unclear whether one stationary policy can resist persistent improvements by all history-dependent policies.

## Formulation

Consider a finite known discrete-time MDP with finite nonempty action sets, at least two states and an absorbing target g. Every state z has positive transition probability P(z|s,a) from each non-target state s and available action a. For each deterministic stationary policy form its transition matrix restricted to non-target states. Assume the spectral radii of these matrices are pairwise distinct, with policies distinguished by their actions outside g. Let F_s^σ(t) be the probability of hitting g by time t from s under a policy σ that may randomize and depend on the full observed history. Each policy is specified independently of the evaluation deadline t.

$$
\exists\pi_{\rm stat,pure}\;\forall s,\sigma:\quad [F_s^\sigma(t)\ge F_s^\pi(t)\text{ eventually}]\Rightarrow[F_s^\sigma(t)=F_s^\pi(t)\text{ eventually}]
$$

For every MDP in this class, is there a deterministic stationary policy π that satisfies the implication for every non-target starting state s and competing policy σ? This is strong overtaking optimality. A weak overtaker is eventually at least as good and strictly better at infinitely many deadlines. The threshold for eventual comparisons can depend on the competitor and starting state.

## What the evidence establishes

- **Ashkenazi-Golan et al. · 18 May 2020** · [Theorem 5.1, p. 14](<https://link.springer.com/content/pdf/10.1007/s10957-020-01681-2.pdf#page=14>) — The deterministic stationary policy minimizing the restricted matrix’s spectral radius eventually strictly beats every other stationary policy, including randomized stationary competitors, from every non-target start.
- **Kozyakin · 2 Jul 2015** · [Theorem 3 and Corollary 1, pp. 12–13, p. 13](<https://arxiv.org/pdf/1507.00492v1#page=13>) — For independent-row matrix families the lower joint spectral radius equals the least spectral radius of an individual matrix. This characterizes an exponential rate for switched products.
- **Ashkenazi-Golan et al. · 18 May 2020** · [Example 4.1, Claim 3, p. 13](<https://link.springer.com/content/pdf/10.1007/s10957-020-01681-2.pdf#page=13>) — Outside the generic setting, there are MDPs in which every policy is eventually beaten by another policy, so even the weaker overtaking optimum can fail to exist.
- **Ashkenazi-Golan et al. · 18 May 2020** · [Theorem 6.1, pp. 16–17, p. 16](<https://link.springer.com/content/pdf/10.1007/s10957-020-01681-2.pdf#page=16>) — A stationary strongly overtaking optimal policy exists if each initial state already admits a strongly overtaking optimal policy that weakly overtakes every policy using a different initial action distribution.

This asks for maximality among fixed policies over long deadlines under positive, spectrally generic transitions. Optimizing separately for each known deadline is a different problem.

## Source

Galit Ashkenazi-Golan, János Flesch, Arkadi Predtetchinski, Eilon Solan · [Reachability and Safety Objectives in Markov Decision Processes on Long but Finite Horizons](<https://link.springer.com/content/pdf/10.1007/s10957-020-01681-2.pdf#page=18>) · JOTA 185(3), 945–965 (2020) · Section 8, first paragraph, with genericity on p. 14 and strong overtaking on p. 6, p. 18.

[Original formulation · 2019 preprint, p. 31](<https://arxiv.org/pdf/1911.05578v1#page=31>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-414) · [All questions](../../../README.md)
