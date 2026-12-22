# Can cross-learning attain the same graph-dependent rate when contexts return?

FRL-412 · Revision 1 · Open question · Posed 12 Feb 2024 · [FrontierRL](https://frontierrltheory.com/questions/frl-412.html)

Exploration › Contextual graph feedback · Adversarial contexts, stochastic rewards · Minimax expected regret

An action may reveal counterfactual reward information about several actions and contexts. The order in which a learner revisits contexts could create extra exploration costs when the feedback is directional.

## Formulation

There are K≥2 actions, M≥1 contexts and T rounds. The learner knows a directed graph G on the actions. Each vertex either has a self-loop or receives edges from every other vertex. An arbitrary context sequence c₁,…,c_T is fixed in advance and revealed one at a time. Rewards are independent identically distributed [0,1]^{M×K} tables with unknown mean μ. After seeing c_t the learner chooses a_t, earns its reward at context c_t. Its feedback consists of all entries of the current table for every context and every action to which a_t has an edge. Let β_M(G) be the maximum Σ_c |I_c| over M pairwise disjoint independent vertex sets, possibly empty, with no directed edge from I_i to I_j for i strictly below j. Independence means no edge between distinct vertices in either direction.

$$
\inf_\pi\sup_{c_{1:T},P}\mathbb E_{\pi,P}\sum_{t=1}^T(\max_a\mu_{c_t,a}-\mu_{c_t,a_t})= \widetilde\Theta\!\left(\sqrt{\beta_M(G)T}\right)
$$

For every known strongly observable graph and T≥β_M(G)^3, can a learner attain this rate, with only logarithmic factors in T, M and K, when visits to a context can be arbitrarily interleaved and the reward means are unknown? The supremum is over deterministic context sequences and all reward-table laws. Independence across rounds is an explicit convention for the stochastic model, with arbitrary within-table dependence. Computational cost is unrestricted. The displayed equality is an editorial formulation of the authors' upper–lower bound gap.

## What the evidence establishes

- **Wen et al. · Dec 2024** · [Theorems 1.1 and 1.3, p. 3](<https://proceedings.neurips.cc/paper_files/paper/2024/file/7659d52f74f46dabf53f221a92bc97ab-Paper-Conference.pdf#page=3>) — The lower bound scales as the square root of β_M(G)T. An efficient algorithm matches that rate up to logs when every context appears in a single contiguous block.
- **Wen et al. · Dec 2024** · [Theorem 1.4, p. 3](<https://proceedings.neurips.cc/paper_files/paper/2024/file/7659d52f74f46dabf53f221a92bc97ab-Paper-Conference.pdf#page=3>) — For unrestricted context sequences, the known upper bound replaces β_M(G) by the minimum of the graph's maximum acyclic subgraph size and the largest union of M disjoint independent sets ignoring between-set directions.
- **Wen et al. · Dec 2024** · [Corollary 1.5, p. 4](<https://proceedings.neurips.cc/paper_files/paper/2024/file/7659d52f74f46dabf53f221a92bc97ab-Paper-Conference.pdf#page=4>) — The original lower bound is met up to logs for undirected graphs or transitively closed directed graphs even with returning contexts.
- **Huang & Huang · 27 Jul 2026** · [Theorem 1 (Formal), stochastic-context model, p. 10](<https://arxiv.org/pdf/2502.04678v2#page=10>) — Under independent identically distributed contexts of unknown law, a new algorithm obtains expected regret of order √(α(G)T) up to logarithms, including obliviously adversarial losses. The authors provide a Lean development for their theorem.

The context order can be arbitrary and future contexts are unknown. Independently drawn contexts have a different regret guarantee.

## Source

Yuxiao Wen, Yanjun Han, Zhengyuan Zhou · [Stochastic contextual bandits with graph feedback: from independence number to MAS number](<https://proceedings.neurips.cc/paper_files/paper/2024/file/7659d52f74f46dabf53f221a92bc97ab-Paper-Conference.pdf#page=9>) · NeurIPS 2024 · Section 4.3, gap between upper and lower bounds, p. 9.

[Original formulation · 2024 preprint, p. 10](<https://arxiv.org/pdf/2402.18591v1#page=10>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-412) · [All questions](../../../README.md)
