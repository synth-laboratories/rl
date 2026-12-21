# When can learning rules anticipate each other exactly?

FRL-189 · Revision 1 · Open question · Posed 8 Mar 2022 · [FrontierRL](https://frontierrltheory.com/questions/frl-189.html)

Optimization › Opponent-aware learning · Differentiable games · Exact consistency

Two learners may each plan their update around the update they expect from the other. When do both expectations agree with the update rules the learners actually use?

## Formulation

Two players have parameters θ₁ and θ₂ in Euclidean spaces and smooth losses L₁ and L₂ of their joint parameter θ. Take a common positive look-ahead rate α. Each player considers its loss with the opponent’s parameters shifted by that opponent’s actual update. The proposed update maps f₁ and f₂ are differentiable functions of both parameters, defined on the full Euclidean parameter space. In each equation differentiate the entire composed loss with respect to the player’s current parameters, including the derivative through the opponent’s update. Require both equations at every joint parameter.

$$
f_i(\theta)=-\alpha D_i\!\left[L_i\big(\theta_i,\theta_{-i}+f_{-i}(\theta)\big)\right],\qquad i=1,2.
$$

Given the two losses and the common look-ahead rate, ask when there exists a pair of differentiable maps satisfying both equations everywhere. The authors ask about existence in general differentiable games.

## What the evidence establishes

- **Willi et al. · Jul 2022** · [Proposition 4.3 and Proposition 4.4, p. 5](<https://proceedings.mlr.press/v162/willi22a/willi22a.pdf#page=5>) — An infinite hierarchy of opponent look-ahead updates gives consistent maps if the hierarchy and the required derivatives converge. Competitive gradient descent can fail the same consistency equations.
- **Willi et al. · Jul 2022** · [Propositions 4.5–4.7, p. 6](<https://proceedings.mlr.press/v162/willi22a/willi22a.pdf#page=6>) — The authors exhibit multiple linear consistent updates for the Tandem game and give an explicit consistent update for the Hamiltonian game. The Tandem examples separate consistency from preserving stable fixed points.
- **Duque et al. · 6 Feb 2025** · [Theorem 1, p. 5](<https://arxiv.org/pdf/2406.14662v3#page=5>) — Duque and coauthors rewrite the one-step LOLA shaping term using advantage alignment when the opponent is modeled by a policy-gradient step. This specifies the opponent’s update before differentiating.

The target requires exact equality across the full parameter space, including values outside the bounded regions used in the numerical experiments.

## Source

Timon Willi, Alistair Letcher, Johannes Treutlein, Jakob Foerster · [COLA: Consistent Learning with Opponent-Learning Awareness](<https://proceedings.mlr.press/v162/willi22a/willi22a.pdf#page=9>) · ICML 2022 · Section 7, Conclusion and Future Work, p. 9.

[Original formulation · March 2022 preprint, p. 10](<https://arxiv.org/pdf/2203.04098v1#page=10>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-189) · [All questions](../../../README.md)
