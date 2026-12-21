# Can a learner use visible contexts to reach the square-root horizon bound?

FRL-219 · Revision 1 · Open question · Posed 14 Feb 2026 · [FrontierRL](https://frontierrltheory.com/questions/frl-219.html)

Learning theory › Contextual reinforcement learning · Observed random levels · Horizon and regret

Each episode starts with a visible descriptor for a new draw from a population of environments. How much does a longer decision horizon cost when the learner can share information across contexts?

## Formulation

In each of T episodes, observe a context drawn independently from an unknown fixed distribution on a finite set. Then take H actions and observe the resulting states and step losses in [0,1]. Every context induces an MDP on A actions and the same S states split into H+1 disjoint layers, with a common start and terminal state and transitions only to the next layer. The true context-dependent mean loss and transition functions belong to finite classes F and P with that layer structure. The learner has batch least-squares and transition log-loss fitting oracles on past trajectories. Pseudo-regret sums expected loss gaps at the sampled contexts against the optimal policy for each context.

$$
R_T\le \widetilde O\!\left(\sqrt{HTSA\log(|\mathcal F||\mathcal P|/\delta)}\right)
$$

Can one oracle-efficient algorithm meet the displayed bound with probability at least 1−δ uniformly in the model and T? The square-root horizon target comes from the authors’ comparison with the known-dynamics lower bound. S counts states across all layers.

## What the evidence establishes

- **Levy et al. · Jul 2026** · [Theorem 3.1, p. 6](<https://raw.githubusercontent.com/mlresearch/v306/main/assets/levy26b/levy26b.pdf#page=6>) — Optimistic policy updates with batch fitting give the root dependence on state count, action count and episodes, with an H⁴ factor outside the root.
- **Levy & Mansour · 22 Jul 2022** · [Section 6, Theorem 6.2, p. 9](<https://arxiv.org/pdf/2207.11126v1#page=9>) — With known, context-independent transitions, an expected-regret construction gives a square-root horizon factor in the leading comparison, together with a reward-class size term. The construction links total states to horizon and width.
- **Qian et al. · Dec 2024** · [Theorem 3.1, p. 4](<https://proceedings.neurips.cc/paper_files/paper/2024/file/f18222190deda602622b3ed90d28bd98-Paper-Conference.pdf#page=4>) — Layerwise exploration attains square-root episode regret with few batch density-estimation calls for contexts whose MDPs can share a state across layers. The guarantee has larger state and action powers.
- **Levy et al. · Jul 2023** · [Theorem 15 and Section 7, p. 9](<https://proceedings.mlr.press/v202/levy23a/levy23a.pdf#page=9>) — With online regression oracles, a policy-cover method gives a horizon factor of H to the power 2.5 after substituting bounded finite-class oracle regret. It allows adversarially chosen contexts.

Adversarially changing the stream of level descriptors or hiding a descriptor from the agent changes the information model.

## Source

Orin Levy, Aviv Rosenberg, Alon Cohen, Yishay Mansour · [Near-Optimal Regret for Policy Optimization in Contextual MDPs with General Offline Function Approximation](<https://raw.githubusercontent.com/mlresearch/v306/main/assets/levy26b/levy26b.pdf#page=8>) · ICML 2026 · Section 5, Discussion and Conclusion, p. 8.

[Original formulation · February 2026 preprint, p. 8](<https://arxiv.org/pdf/2602.13706v1#page=8>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-219) · [All questions](../../../README.md)
