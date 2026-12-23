# Can active reward learning skip its initial tour of the environments?

FRL-531 · Revision 1 · Open question · Adapted from the formulation of 2 Nov 2026 · [FrontierRL](https://frontierrltheory.com/questions/frl-531.html)

Imitation learning › Inverse reinforcement learning · Adaptive choice of expert demonstration environment · Worst-case regularized transfer loss

An expert can demonstrate the same goal under many dynamics. Can the learner direct its first query using the same adaptive rule that it uses after collecting demonstrations?

## Formulation

A finite ordered menu of H-stage tabular MDPs shares states, actions and features φ with norm at most Bφ. Each environment P specifies an initial law and transitions. For a reward θ·φ, write πₚ(θ) for its optimal policy with entropy bonus at inverse temperature η, V⋆ₚ for the optimal regularized value and ℋₚ for its Hessian in θ. Rewards use a known closed parameter ball of radius Bθ centered at zero. In each of n rounds the learner selects P and obtains m independent trajectories of the expert πₚ(θᴱ), with the same unknown parameter θᴱ in that ball throughout. Let Πₚ project orthogonally onto the image of ℋₚ(0). Let U be the sum of these images of positive joint dimension dᵤ. Under the expert in P, form the covariance Σₚ of the projected sum of trajectory features. Define d★ as dᵤ times the largest spectral norm over environments of the covariance sandwiched between two copies of the positive square root of the pseudoinverse of ℋₚ(θᴱ). Start at θ₀=0. After each round minimize over the ball the sum, over rounds i so far, of V⋆ₚᵢ(Πₚᵢθ) minus the inner product of θ with the projected batch average of trajectory feature sums. Choose the minimum-norm minimizer.

$$
\max_{P\in\mathcal P}\bigl[V_P^*(\theta^E)-V_P^{\pi_P(\theta_n)}(\theta^E)\bigr]\le C\,\frac{d_\star d_U\log(2nm)\log(3\eta d_\star nm/\delta)}{nm}
$$

Use the active branch of Algorithm 4 from round one. Before each selection, evaluate all Hessians at the latest estimate. On U, add the Hessians of all earlier selections, counting repeats, to ηH²Bφ² times the identity to form A. Choose the first environment maximizing log det(A+ℋₚ). For every n ≥ 2, confidence parameter δ in (0,1) and batch size 1 ≤ m ≤ ηd★H², does the displayed bound hold with probability at least 1−δ for a universal C? The loss compares the optimal regularized value with the value of the final fitted policy, both evaluated under the expert reward.

## What the evidence establishes

- **Villin et al. · 2 Nov 2026** · [Lemma 3.3, Remark 3.4 and Theorem 3.6, p. 5](<https://arxiv.org/pdf/2611.03296v1#page=5>) — The log-determinant choice criterion gives the stated transfer rate after the true accumulated information has met Equation (4) by round n/2. A round-robin sweep supplies a sufficient bound on that onset.
- **Villin et al. · 2 Nov 2026** · [Appendix E, Theorem E.1, p. 29](<https://arxiv.org/pdf/2611.03296v1#page=29>) — A schedule computed from Hessians at θ=0 chooses all dynamics before seeing demonstrations. Its information-gain bound carries an exponential curvature factor and applies after an information threshold.
- **Villin et al. · 2 Nov 2026** · [Appendix I.2, Figure 6 and the discussion following Figure 7, p. 37](<https://arxiv.org/pdf/2611.03296v1#page=37>) — The experiments include an online configuration that uses the active rule from its first round.
- **Kleine Buening et al. · 14 May 2024** · [Algorithm 2 and §5.1, p. 5](<https://arxiv.org/pdf/2210.14972v3#page=5>) — Bayesian environment design adaptively chooses the next dynamics using posterior regret. Its experimental results do not provide a high-probability rate for the Hessian selector.

The authors discuss replacing the initial round-robin phase and test the active rule from the start. This formulation strengthens that direction to an all-budget guarantee with exact tabular calculations, a specified ridge and fixed tie rules. The published analysis has an information threshold that can depend on the expert.

## Source

Victor Villin, Till Freihaut, Andreas Schlaginhaufen, Christos Dimitrakakis, Maryam Kamgarpour, Giorgia Ramponi · [Inferring Transferable Rewards via Active Inverse Reinforcement Learning](<https://arxiv.org/pdf/2611.03296v1#page=9>) · arXiv 2611.03296v1 · Section 6, first limitation, spanning pp. 8–9, and Appendix I.2 on p. 37, p. 9.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-531) · [All questions](../../../README.md)
