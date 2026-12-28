# How does the unavoidable cost of policy-dependent dynamics scale with the horizon?

FRL-856 · Revision 1 · Open question · Adapted from the formulation of 6 Sept 2026 · [FrontierRL](https://frontierrltheory.com/questions/frl-856.html)

Learning theory › Performative reinforcement learning · Bounded changes to transition probabilities · Smallest possible global stability gap

The published exact-feedback upper bound and a trajectory-budget lower bound have different powers of the effective horizon. The survival-chain example gives a lower bound for every mixture.

## Formulation

Consider a finite discounted Markov decision process with S states, A actions, a fixed initial law, discount γ, and rewards in [0,1]. Each deployment draws a stationary randomized policy π. An arbitrary measurable response sets its reward and transition kernel. Every induced transition row lies within ℓ₁ distance ε_P of one common reference row. The comparator is a single stationary randomized policy evaluated in the response to π. The global gap uses its value improvement. The local gap uses its action advantage under the deployed policy's discounted state occupancy, scaled by h = 1/(1−γ). Let F be the supremum over admissible response maps on finite state and action spaces of the infimum global gap over deployment mixtures. The state and action counts may vary between instances. The mixture may be selected with full knowledge of the map.

$$
F(\gamma,\epsilon_P)=\sup_M\inf_\mu \mathrm{Gap}_{\mathrm{glob}}(\mu)
$$

Determine F as a function of γ and ε_P up to universal multiplicative constants, including small transition radii and saturation at the value scale h. The editorial test isolates the structural floor raised in item (ii). The exact number of trajectories or deployments needed to approach it is a separate quantity.

## What the evidence establishes

- **Mandal · 6 Sept 2026** · [Theorem 3 and Assumption 1, pp. 8–9, p. 9](<https://arxiv.org/pdf/2609.06467v1#page=9>) — Gives an exact-feedback global floor upper bound of γ ε_P h³ plus a term that vanishes with the deployment count.
- **Mandal · 6 Sept 2026** · [Definition 4 and Lemma 4, pp. 6–7, p. 7](<https://arxiv.org/pdf/2609.06467v1#page=7>) — Gives an information-independent lower bound for every mixture on a survival chain, with chain-length and transition-radius dependence.
- **Mandal · 6 Sept 2026** · [Definition 9, Definition 10 and Theorem 5, p. 10, p. 10](<https://arxiv.org/pdf/2609.06467v1#page=10>) — Gives a global gap lower bound of order γ ε_P h in expectation with a bounded number of trajectories and a hidden action.

An occupancy-transfer upper bound and a matching lower bound for a different information model or sample budget need not characterize F. A lower bound against all mixtures under the same row ℓ₁ constraint would address this formulation.

## Source

Debmalya Mandal · [Local and Global Stability in Performative Reinforcement Learning](<https://arxiv.org/pdf/2609.06467v1#page=13>) · arXiv 2609.06467v1 · Section 7, item (ii), p. 13.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-856) · [All questions](../../../README.md)
