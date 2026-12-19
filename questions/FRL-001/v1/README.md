# Do realizability and coverage suffice for online exploration?

FRL-001 · Revision 1 · Conjecture · [FrontierRL](https://frontierrl.vercel.app/questions/frl-001.html)

Exploration › Function approximation · Online RL · Episodes

Suppose a learner can represent the optimal action values and every policy’s visits are well covered. Can it learn from ordinary episodes alone?

## Formulation

Take a finite-horizon Markov decision process with finitely many actions. The supplied finite function class contains the optimal Q-function at each stage. At each stage h, all stochastic Markov policies have state-action occupancies dominated by a common distribution up to the factor below. The learner has no direct sampling access to that distribution and no access to intermediate resets.

$$
C_{\rm cov}=\max_h\inf_{\mu_h}\sup_\pi \left\|d_h^\pi/\mu_h\right\|_\infty
$$

The authors suspect these two conditions are insufficient. A positive answer would give an ε-optimal policy with probability at least 1 − δ using polynomially many episodes in the horizon, actions, coverage, inverse accuracy and log of class size over δ, independently of the number of states.

## What the evidence establishes

- **Mhammedi et al. · 26 Apr 2024** · [Theorem 3.1, p. 5](<https://arxiv.org/pdf/2404.15417v2#page=5>) — SimGolf obtains a polynomial guarantee when the learner can return to states it has visited.
- **Amortila et al. · 4 Jun 2024** · [Theorem 3.2, p. 7](<https://arxiv.org/pdf/2401.09681v2#page=7>) — An online guarantee is possible with a second class that represents occupancy ratios.

A reset changes the data the learner can collect. A supplied ratio class changes what it knows. The conjecture concerns learners given neither resource.

## Source

Zakaria Mhammedi, Dylan J. Foster, Alexander Rakhlin · [The Power of Resets in Online Reinforcement Learning](<https://arxiv.org/pdf/2404.15417v2#page=14>) · arXiv 2404.15417v2 · §5 · first question, p. 14.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrl.vercel.app/results#frl-001) · [All questions](../../../README.md)
