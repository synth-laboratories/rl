# Does sampled self-play reach one policy at high entropy?

FRL-261 · Revision 1 · Conjecture · Posed 1 May 2026 · [FrontierRL](https://frontierrltheory.com/questions/frl-261.html)

Partial observability › Multi-agent self-play · Finite Dec-POMDPs · Almost-sure last iterate

Strong entropy regularization makes the exact self-play flow pick the same policy from every initialization. Does the discrete update trained on sampled episodes settle on that policy too?

## Formulation

Take a finite cooperative Dec-POMDP with a finite horizon and discount γ in (0,1]. Each player uses a softmax over feasible actions at every reachable local action–observation history, with centered logits. After one fresh joint on-policy episode from the initial law, update all blocks by adding η_k times the Eq. (4) sample integrand. At time t this uses γ^t times the score times the common discounted reward-to-go plus γ^tα times the derivative of action entropy at the realized local history, holding that history fixed. Use positive deterministic steps η_k with a divergent sum of steps and a finite sum of their squares. For any α above the game’s flow threshold α′, let θ_α be the unique zero of the exact field.

$$
\forall\theta_0\in\Theta,\qquad \Pr\!\left(\lim_{k\to\infty}\theta_k=\theta_\alpha\right)=1
$$

For every finite centered initialization and every such step sequence, do the logits converge almost surely to θ_α? The one-episode update is the canonical REINFORCE-type instance of the authors’ conjecture for unbiased finite-variance estimates. Its limit would be symmetry-equivariant and identical across independent training runs on the same game.

## What the evidence establishes

- **Forkel et al. · 4 Jun 2026** · [Theorem 3.1, p. 5](<https://arxiv.org/pdf/2511.22581v5#page=5>) — The exact continuous-time field has a unique zero above a finite entropy threshold. Every trajectory converges there and the resulting joint policy is symmetry-equivariant.
- **Borkar & Meyn · 11 Jan 2000** · [Theorems 2.1–2.2, p. 4](<https://faculty.eng.ufl.edu/meyn/wp-content/uploads/sites/671/archive/spm_files/Papers_pdf/ode.pdf#page=4>) — The general ODE method gives almost-sure convergence when the target flow is globally asymptotically stable and a separate scaled-drift condition ensures almost-sure boundedness.
- **Hu et al. · Jul 2020** · [Proposition 1, p. 5](<https://proceedings.mlr.press/v119/hu20a/hu20a.pdf#page=5>) — Other-Play explicitly uses known game symmetries. Its objective equals the return of independently sampling each player’s policy from the uniform mixture of its symmetry transforms.

Differentiating the history-visitation distribution or using a neural PPO actor changes the update.

## Source

Johannes Forkel, Constantin Ruhdorfer, Michael Beukman, Andreas Bulling, Jakob Foerster · [High Entropy Regularization Leads to Symmetry-Equivariant Policies in Dec-POMDPs](<https://arxiv.org/pdf/2511.22581v5#page=10>) · arXiv 2511.22581v5 · Errata, stochastic extension of Theorem 3.1, p. 10.

[First conjecture in the arXiv erratum · May 2026, p. 10](<https://arxiv.org/pdf/2511.22581v3#page=10>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-261) · [All questions](../../../README.md)
