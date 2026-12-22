# Can average-reward learning attain the optimal sample rate with linear memory?

FRL-291 · Revision 1 · Open question · Posed 12 Dec 2026 · [FrontierRL](https://frontierrltheory.com/questions/frl-291.html)

Learning theory › Space-efficient long-run control · Generative average-reward MDP · Queries and memory

An agent can learn optimal long-run control from simulated transitions by retaining multiple value estimates at different scales. The authors ask whether the same sample efficiency is possible with only a constant number of value tables.

## Formulation

Consider a finite time-homogeneous MDP with S states, A actions, known deterministic rewards in [0,1] and unknown transitions. The MDP is weakly communicating, with a communicating set and a possibly empty set transient under every stationary policy. Its optimal average reward ρ* is constant across states. Fix an optimal bias h* solving the average-reward Bellman equation and let B=max h*−min h*≥1. The learner receives ε,δ in (0,1), but has no bound on B. An adaptively chosen simulator query returns a fresh independent successor from the specified state and action. The learner must return a deterministic stationary policy whose long-run expected average reward is at least ρ*−ε from every initial state.

$$
N=\widetilde O(SAB/\varepsilon^2),\qquad M=O(SA)
$$

Can a single algorithm satisfy the policy and query guarantees with probability at least 1−δ and use O(SA) space throughout learning? N counts simulator queries and M counts stored scalar values, as in the paper’s storage model. The guarantee must hold uniformly for every stated model and every choice of optimal Bellman bias h* with span B≥1. The query bound permits logarithmic factors in S, A, B, 1/ε and 1/δ. Space permits only a universal constant factor. The source defines model-free learning by near-linear space in SA, so the linear-space target applies to this memory-based notion.

## What the evidence establishes

- **Lu et al. · 12 Dec 2026** · [Theorem 2 and Table 2 on p. 4, p. 2](<https://arxiv.org/pdf/2612.20059v1#page=2>) — A model-free algorithm uses the target sample rate for every accuracy without knowing the bias span. It retains a logarithmic number of value snapshots, raising the memory to order SA log(2B/ε).
- **Zurek & Chen · 1 Dec 2026** · [Theorem 6.1 and continuation on p. 11, p. 10](<https://arxiv.org/pdf/2612.02786v1#page=10>) — An adaptive model-free algorithm uses O(SA) space and achieves a leading sample term of order SA(B+1)/ε² times log(eSA/δ), plus a term of order SAκ²/ε up to logarithms. The Bellman condition number κ can be arbitrarily large at bounded bias span, leaving a gap for uniform sample bounds.
- **Zurek & Chen · Jul 2025** · [Theorem 1 and Algorithm 1, with Theorem 2 on pp. 6–7, p. 5](<https://raw.githubusercontent.com/mlresearch/v291/main/assets/zurek25a/zurek25a.pdf#page=5>) — Empirical-model planning attains the optimal span-based sample rate up to logs without prior span knowledge. The fixed-accuracy guarantee is Theorem 2. Its empirical transition table can require order S²A storage.

Removing access to the simulator would also require finding informative states along the agent's own trajectory.

## Source

Chenyu Lu, Zijun Chen, Zihan Zhang · [Optimal Model-Free Sample Complexity for Time-Homogeneous MDPs](<https://arxiv.org/pdf/2612.20059v1#page=17>) · arXiv 2612.20059v1 · Section 6, first open question, average-reward case, with Theorem 2 on p. 2 and model on pp. 4–5, p. 17.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-291) · [All questions](../../../README.md)
