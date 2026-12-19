# What sets the speed of softmax policy gradient?

FRL-005 · Revision 2 · Open question · [FrontierRL](https://frontierrl.vercel.app/questions/frl-005.html)

Optimization › Softmax policy gradient · Bandits · Reward shortfall

The late error coefficient is known for each fixed bandit. How sharp a guarantee holds from the first iteration?

## Formulation

Use a bandit with K ≥ 2 actions, rewards in [0, 1], a unique best action and softmax logits. Start at uniform probabilities and apply the exact gradient of expected reward with step size 2/5. Let Δ denote the gap between the best and second-best actions.

$$
\theta_{t+1}=\theta_t+\tfrac25\left.\nabla_\theta(\pi_\theta^{\mathsf T}r)\right|_{\theta=\theta_t}
$$

Close the gap between the upper and lower factors for expected reward shortfall at iteration t. Determine the dependence on the number of actions and reward gaps when the guarantee must hold for all t ≥ 1.

## What the evidence establishes

- **Mei et al. · 2 Jun 2022** · [Theorem 3, p. 4](<https://arxiv.org/pdf/2005.06392v3#page=4>) — The uniform-start upper bound on shortfall is 5K²/t for every t ≥ 1.
- **Mei et al. · 2 Jun 2022** · [Theorem 9 and Remark 5, p. 9](<https://arxiv.org/pdf/2005.06392v3#page=9>) — Mei et al. obtained a lower bound of Δ²/(6t) for sufficiently large t.
- **Wang et al. · 22 Oct 2026** · [Theorem 2, (10) · see also (B.13), p. 14, p. 5](<https://arxiv.org/pdf/2503.22244v3#page=5>) — The normalized exact update on a single continuing state with discount zero gives the bandit update. By Theorem 2, t times the shortfall tends to 5(K − 1)/(2K) for each fixed instance. Appendix B.2 gives the suboptimal-action limits.

A fixed-instance limit allows the time to approach it to depend on the rewards. A uniform guarantee also covers bandits whose gaps vary with the evaluation budget. Keep the exact gradient and step size fixed.

## Source

Jincheng Mei, Chenjun Xiao, Csaba Szepesvári, Dale Schuurmans · [On the Global Convergence Rates of Softmax Policy Gradient Methods](<https://arxiv.org/pdf/2005.06392v3#page=9>) · arXiv 2005.06392v3 · Remark 5 · bandit example, p. 9.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrl.vercel.app/results#frl-005) · [All questions](../../../README.md)
