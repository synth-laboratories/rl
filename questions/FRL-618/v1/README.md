# Do unregularized exact, categorical, or quantile distributional Q-learning converge in tabular control?

FRL-618 · Revision 1 · Open question · Adapted from the formulation of 21 Jul 2017 · [FrontierRL](https://frontierrltheory.com/questions/frl-618.html)

Optimization › Distributional RL · Tabular control · Almost-sure convergence

While distributional policy evaluation contracts in Wasserstein and Cramér metrics, the unregularized distributional Bellman optimality operator is not a contraction and can admit multiple fixed points. Do unregularized tabular exact, categorical (C51), or quantile (QR-DQN) distributional Q-learning converge almost surely?

## Formulation

Consider a finite discounted tabular MDP (S,A,P,r,γ) with bounded rewards. Let T⋆ be the exact distributional Bellman optimality operator selecting a greedy action maximizing expected return at each next state, let Π_C T⋆ be the categorical projection operator (C51) onto N fixed atoms, and let Π_W T⋆ be the quantile projection operator (QR-DQN) onto N quantiles, with no entropy regularization or tie-breaking smoothing. Consider synchronous or asynchronous Robbins–Monro stochastic approximation updates for these operators.

$$
\eta_{t+1}(s,a)=(1-\alpha_t)\eta_t(s,a)+\alpha_t\left(\Pi\mathcal{T}^\star\eta_t\right)(s,a),\qquad \Pi\in\{\mathrm{Id},\Pi_C,\Pi_W\}.
$$

For unregularized tabular control (with arbitrary tie-breaking or with a unique optimal policy), characterize whether synchronous and asynchronous exact distributional Q-learning, categorical C51, and quantile QR-DQN converge almost surely to a fixed point of the corresponding operator—or exhibit persistent limit cycles even when the optimal policy is unique.

## What the evidence establishes

- **Bellemare et al. · 21 Jul 2017** · [Propositions 1–2, p. 4, and Section 4.2, p. 5, p. 4](<https://arxiv.org/pdf/1707.06887v1#page=4>) — Shows the distributional Bellman optimality operator T⋆ is not a contraction in any Wasserstein metric and can fail to converge pointwise when optimal policies are non-unique.
- **Dabney et al. · 27 Oct 2017** · [Section 3, Proposition 2, pp. 4–5, p. 5](<https://arxiv.org/pdf/1710.10044v1#page=5>) — Proves contraction of quantile distributional policy evaluation Π_W T^π in maximal Wasserstein distance while leaving control convergence open.
- **Rowland et al. · 22 Feb 2018** · [Propositions 2–3 and Section 4, pp. 4–7, p. 5](<https://arxiv.org/pdf/1802.08163v1#page=5>) — Proves contraction of categorical policy evaluation Π_C T^π in Cramér distance and notes that control operators Π_C T⋆ remain non-contractive with open convergence behavior.

Entropy-regularized or soft-Bellman distributional operators (which restore contraction) are excluded. The question concerns unregularized hard-max distributional control operators.

## Source

Marc G. Bellemare, Will Dabney, Rémi Munos · [A Distributional Perspective on Reinforcement Learning](<https://arxiv.org/pdf/1707.06887v1#page=5>) · arXiv 1707.06887v1 · Section 3, Proposition 2, p. 4, and Section 4.2, p. 5.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-618) · [All questions](../../../README.md)
