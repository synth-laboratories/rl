# Can efficient imitation use fewer queries and rollouts together?

FRL-021 · Revision 1 · Open question · Posed 31 Jul 2026 · [FrontierRL](https://frontierrltheory.com/questions/frl-021.html)

Learning theory › Interactive imitation · Expert actions · Queries and episodes

The learner can ask an expert what to do in the states it visits. Can it save both expert time and interaction with the environment?

## Formulation

The learner runs its own policies in an unknown finite-horizon MDP. Rewards are hidden. At visited states it may request actions from the expert, who can be stochastic and suboptimal. A bounded, possibly nonconvex class Q contains the expert’s action values. The benchmark allows pointwise evaluation and linear maximization of empirical objectives over each stage’s class. It receives neither value labels nor a model.

$$
J(\pi_E)-J(\widehat\pi)\le\varepsilon,\qquad N_E,N_L=\widetilde O(\varepsilon^{-2})
$$

Can a computationally efficient algorithm attain the value guarantee with probability at least 1 − δ while using inverse-square dependence on ε for both expert queries and learner episodes? Specify the optimization oracle and polynomial call budget. Include structural costs and logarithmic dependence on class size, or on sup-norm covering numbers for infinite classes.

## What the evidence establishes

- **Viano et al. · 13 Nov 2026** · [Theorem 3.1 and oracle discussion on p. 6, p. 5](<https://arxiv.org/pdf/2607.29617v2#page=5>) — OVI gives an efficient bound with inverse fourth powers. Appendix F.1 obtains inverse-square rates under convexity.
- **Viano et al. · 13 Nov 2026** · [Theorem H.1, p. 60](<https://arxiv.org/pdf/2607.29617v2#page=60>) — OVI+ attains an inverse-square expert query bound. The learner rollout bound still has an inverse fourth power.
- **Viano et al. · 13 Nov 2026** · [Theorem I.1, p. 64](<https://arxiv.org/pdf/2607.29617v2#page=64>) — Q-OVI attains both statistical targets by working with a cover of the function class. Its computation can scale with the size of that cover.
- **Viano et al. · 31 Jul 2026** · [§6 · first future direction, p. 12](<https://arxiv.org/pdf/2607.29617v1#page=12>) — The first version raised efficient inverse-square learning for nonconvex classes. The November revision explicitly specifies both resources.

Convexity, realizability of the expert policy or freely enumerating a large cover would change the question. The operational meaning of efficiency must include the chosen oracle model.

## Source

Luca Viano, Antoine Moulin, Audrey Huang, Volkan Cevher, Philip Amortila, Dylan J. Foster · [When Does On-Policy Interaction Help? Representational Tradeoffs in Value-Based Imitation Learning](<https://arxiv.org/pdf/2607.29617v2#page=12>) · arXiv 2607.29617v2 · §6 · first future direction, p. 12.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-021) · [All questions](../../../README.md)
