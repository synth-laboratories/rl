# How many episodes certify a good hierarchy of skills?

FRL-039 · Revision 2 · Open question · Posed 31 Jul 2026 · [FrontierRL](https://frontierrltheory.com/questions/frl-039.html)

Exploration › Hierarchical reinforcement learning · Sparse rewards · Episodes to certification

An agent learns one way to cross a room and can reuse it in many rooms. How long until it can tell from its own data that its route and its individual moves are good enough?

## Formulation

The agent chooses a subproblem H times per episode and takes h steps per choice. Subproblems share an unknown transition law on S states and A actions. The hierarchy and rewards are known. Every valid full episode and every subproblem trajectory earns at most one in its respective reward. Under Assumption 3.1 a local shortfall of x controls both the change in exit law, at most 2x in ℓ₁, and the change in expected global reward during the subproblem, at most x.

$$
\tau=\widetilde O\!\left(\frac{SAHh}{\varepsilon^2}\right)
$$

Can the sparse version of HBPI-UCRL stop within this many episodes and return an ε-optimal hierarchical policy with probability at least 1 − δ? The authors target the leading term for small δ, with logarithmic confidence dependence and no extra factor for the number of global states or subproblems.

## What the evidence establishes

- **Jonsson et al. · 31 Jul 2026** · [Assumption 3.1, p. 5](<https://arxiv.org/pdf/2607.29294v1#page=5>) — Local suboptimality must control both the destination and the global rewards. An arbitrary decomposition can fail these conditions.
- **Jonsson et al. · 31 Jul 2026** · [Theorem 4.2, p. 7](<https://arxiv.org/pdf/2607.29294v1#page=7>) — The proved leading term in the small-failure-probability regime grows with the square of each horizon.
- **Drappo et al. · May 2025** · [Corollary 4.2, p. 7](<https://raw.githubusercontent.com/mlresearch/v258/main/assets/drappo25a/drappo25a.pdf#page=7>) — A related regret guarantee treats a hierarchy with a known destination for each successful subtask.
- **Jonsson et al. · 31 Jul 2026** · [Section 5, comparison with Drappo et al., p. 8](<https://arxiv.org/pdf/2607.29294v1#page=8>) — Converting that regret bound into a policy guarantee brings in the number of subtasks and worse dependence on failure probability.

The stopping time must be observable by the learner. Knowing afterwards when its policy first became good does not give that certificate. The comparator uses optimal subproblem policies within the given hierarchy.

## Source

Anders Jonsson, Emilie Kaufmann, Gianmarco Tedeschi, Lorenzo Steccanella · [Sample Efficient Hierarchical Reinforcement Learning via Best Policy Identification](<https://arxiv.org/pdf/2607.29294v1#page=9>) · arXiv 2607.29294v1 · Section 6, discussion of Figure 2a, p. 9.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-039) · [All questions](../../../README.md)
