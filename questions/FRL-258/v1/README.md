# Can players reach approximate equilibrium while near-best responders keep their policies?

FRL-258 · Revision 1 · Conjecture · Posed 21 Jan 2022 · [FrontierRL](https://frontierrltheory.com/questions/frl-258.html)

Learning theory › Satisficing policy revision · Finite stochastic games · Finite path to equilibrium

A player whose policy is already close to a best response keeps it. Can a sequence of changes by the other players always reach a profile where every player is within the same tolerance?

## Formulation

Consider any finite discounted stochastic game with at least three players, a publicly observed state, finite action sets, and a transition kernel depending on the joint action. Each player has its own stage cost and discount factor in [0,1). Each stationary policy maps a state to an action distribution, and players draw their actions independently given the state. At a profile π, let gᵢ(π) be the maximum, over start states and unilateral stationary deviations, of the reduction in player i’s expected discounted cost. Fix any positive ε and initial profile π₀. A player with gᵢ(πₖ)≤ε keeps its policy. A player whose gap gᵢ(πₖ) exceeds ε may choose any stationary policy. Changes by several players may occur at once.

$$
\exists K<\infty:\quad \max_i g_i(\pi_K)\le\epsilon,\qquad g_i(\pi_k)\le\epsilon\implies\pi_{k+1}^i=\pi_k^i\quad(k<K)
$$

Does a finite path of stationary profiles satisfying both conditions exist for every such game, every positive ε and every starting profile? The same ε sets the threshold for keeping a policy and the target at the endpoint. The 2022 revision conjectures the extension to general games.

## What the evidence establishes

- **Yongacoglu et al. · 20 Feb 2023** · [Theorem 3.6, p. 11](<https://arxiv.org/pdf/2110.04638v4#page=11>) — Every finite symmetric stochastic game admits these paths for every ε≥0 from any initial stationary profile.
- **Yongacoglu et al. · 20 Feb 2023** · [Theorem 3.8, p. 13](<https://arxiv.org/pdf/2110.04638v4#page=13>) — The theorem proves the positive-tolerance path property for any two-player finite stochastic game, including general-sum games without symmetry.
- **Fu et al. · 27 Sept 2025** · [Corollary 3 and the open problems on p. 13, p. 11](<https://arxiv.org/pdf/2509.23157v1#page=11>) — The preprint establishes paths from any stationary randomized profile in finite stochastic games when exact best responders keep their policies. Exact best responses are tested from every state.
- **Yongacoglu et al. · Dec 2024** · [Theorem 1, bound discussed in Section 6, p. 9](<https://proceedings.neurips.cc/paper_files/paper/2024/file/b6e271e596574f2b2dfadec6b3ba22a4-Paper-Conference.pdf#page=9>) — For finite normal-form games, exact best-response freezing allows a path to Nash equilibrium from any mixed profile, with length bounded by the number of players.

Restricting changes to a fixed policy grid or requiring a decentralized learner to discover the path adds conditions absent from this existence question.

## Source

Bora Yongacoglu, Gürdal Arslan, Serdar Yüksel · [Satisficing Paths and Independent Multi-Agent Reinforcement Learning in Stochastic Games](<https://arxiv.org/pdf/2110.04638v4#page=22>) · arXiv 2110.04638v4 · Section 7.1, first question. See Definitions 2.3 and 3.4–3.5., p. 22.

[Original conjecture · January 2022 revision, p. 21](<https://arxiv.org/pdf/2110.04638v2#page=21>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-258) · [All questions](../../../README.md)
