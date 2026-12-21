# When does one way of intervening always earn at least as much as another?

FRL-131 · Revision 1 · Open question · Posed Dec 2024 · [FrontierRL](https://frontierrltheory.com/questions/frl-131.html)

Planning › Causal policy design · Contextual mixed intervention scopes · Graph-uniform reward dominance

A planner can choose which variables to set and which observations to use in each decision. The question is when the causal graph alone can guarantee that one such choice gives at least as much expected reward as another.

## Formulation

Take a known causal graph G on finitely many finite-valued variables with a numeric reward node Y, acyclic directed edges, and possible bidirected edges for hidden confounding. Fix the eligible intervention targets and observable contexts, excluding Y. A scope S chooses targets and assigns a set of contexts Cₓ, excluding X itself, to each target X. Replacing incoming edges at each target with arrows from its contexts must leave the directed graph acyclic. Each intervention replaces the target’s mechanism with a decision rule on its contexts. Other mechanisms operate as usual. For each structural causal model M compatible with G, define V*_M(S) as the maximum expected Y over all such rules.

$$
S^{\prime}\succeq_G S\ \Longleftrightarrow\ \forall M\sim G,\quad V_M^\star(S^{\prime})\ge V_M^\star(S)
$$

Find a sound and complete graphical rule for this comparison between two admissible scopes. Each scope may use its own maximizing rule in each model, with the same graph and variable domains. The question singles out the pairwise order in the authors’ broader request about minimality and possible optimality. Equality in every model makes two scopes equivalent in this order.

## What the evidence establishes

- **Lee & Bareinboim · Dec 2020** · [Theorem 3, with Proposition 4 on p. 8, p. 9](<https://proceedings.neurips.cc/paper/2020/file/61a10e6abb1149ad9d08f303267f9bc4-Paper.pdf#page=9>) — The graph tests certify some comparisons by adding observations, or by adding interventions and checking whether the resulting context can represent the information needed for optimal reward.
- **Gultchin et al. · Jul 2023** · [Propositions 3.2–3.3, p. 3](<https://proceedings.mlr.press/v216/gultchin23a/gultchin23a.pdf#page=3>) — One result identifies graph patterns where some model rewards contextual rules over every constant intervention. The other establishes a graph pattern where a constant intervention suffices.
- **Merwijk et al. · Jun 2022** · [Theorem 7, p. 3](<https://cdn.aaai.org/ojs/21242/21242-13-25255-1-2-20220628.pdf#page=3>) — For a soluble influence diagram with a fixed set of decisions, iterative removal of nonrequisite information links completely detects whether observing one chance variable can improve the optimal value.
- **Park & Lee · 10 Nov 2026** · [Theorem 4, p. 31](<https://arxiv.org/pdf/2611.14066v1#page=31>) — For constant-valued interventions represented by a maximal ancestral graph, a target set is minimal exactly when all its targets are ancestors of the reward after deleting incoming edges at those targets.

The comparison uses the graph before outcomes are observed. A context may be generated during the same trial as long as it can inform its intervention in the resulting acyclic graph.

## Source

Elias Bareinboim, Junzhe Zhang, Sanghack Lee · [An Introduction to Causal Reinforcement Learning](<https://arxiv.org/pdf/2606.24160v1#page=114>) · arXiv 2606.24160v1 · Section 6.2, Discussion on contextual mixed policies, p. 114.

[Original formulation · December 2024 report, p. 114](<https://ics.uci.edu/~dechter/courses/ics-295cr/2024-25_Q2_Winter/papers/r65.pdf#page=114>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-131) · [All questions](../../../README.md)
