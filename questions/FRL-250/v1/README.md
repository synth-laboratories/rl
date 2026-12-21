# Can adaptive exploration lower the regret exponent for a controlled diffusion?

FRL-250 · Revision 1 · Open question · Posed 1 Jul 2025 · [FrontierRL](https://frontierrltheory.com/questions/frl-250.html)

Exploration › Diffusion exploration · Scalar stochastic control · Expected episodic regret

An exploratory control changes both the drift and the volatility of this system. Can a controller that adapts its exploration to past episodes improve the power of the cumulative regret bound?

## Formulation

Each episode runs for time T from the same scalar state x₀. With vector action u, the drift and each coefficient of standard Brownian noise are linear in (x,u) with unknown coefficients. The control loadings Dⱼ in the volatility satisfy ΣⱼDⱼDⱼᵀ ≻ 0. Known running and terminal costs are nonnegative multiples of x². A model-free actor–critic uses one fresh trajectory per episode, recording the exact state and the action it drew at each sampling time. The actor uses Gaussian feedback with mean Φₙx and covariance Γₙ. The covariance and the critic’s entropy temperature can depend on earlier trajectories. Hold sampling at the baseline mesh scale T(n+1)^(−5/8) to compare exploration at the same observation frequency.

$$
\mathbb E\!\left[\sum_{n=1}^N(J^*-J(\Phi_n,\Gamma_n))\right]\in\widetilde O(N^\beta),\quad\beta<3/4.
$$

Is there one adaptive method and a power β below three quarters that give this expected regret bound for every model in the class, with constants allowed to depend on the model? J is the negative of the quadratic cost evaluated for the Gaussian feedback on the relaxed diffusion. J* is the continuous-time full-information optimum. The paper charges episodes and evaluates the relaxed feedback. Fixing its mesh and asking for a smaller power are editorial choices that make the comparison precise.

## What the evidence establishes

- **Huang & Zhou · 16 Sept 2026** · [Theorem 5, with Algorithm 1 on p. 11 and the sampling schedule on p. 12, p. 16](<https://arxiv.org/pdf/2507.00358v3#page=16>) — With adaptive covariance, adaptive critic temperature and a shrinking observation mesh, the authors report expected relaxed-policy regret of order N to the three-quarters up to logarithms from zero and nonzero starts.
- **Huang et al. · 17 Sept 2025** · [Theorem 4.2, p. 15](<https://yiliehuang.github.io/files/LQ_SICON_2025.pdf#page=15>) — A predetermined covariance schedule with a fixed entropy temperature gives the same regret power for nonzero initial state in the same scalar-state problem.
- **Blanchet et al. · 27 Oct 2026** · [Theorem 3.5 and Assumption A.4 on p. 13, p. 22](<https://arxiv.org/pdf/2610.36758v1#page=22>) — Model fitting and greedy policies give near-logarithmic episodic regret with high probability under constant diffusion covariance and additional coverage and regularity conditions. Its comparator is the optimal policy of a fixed-mesh Euler model.
- **Szpruch et al. · 15 Sept 2023** · [Theorems 2.3–2.4 and Eq. (2.2) on p. 4, p. 11](<https://arxiv.org/pdf/2208.04466v3#page=11>) — Two Gaussian exploration schemes achieve square-root expected regret up to logarithms with action-independent volatility and Bayesian estimation of the drift.

Evaluating physical sample-and-hold controls at a fixed mesh changes both the feedback actually deployed and the regret being measured.

## Source

Yilie Huang, Xun Yu Zhou · [Data-Driven Exploration for a Class of Continuous-Time Indefinite Linear–Quadratic Reinforcement Learning Problems](<https://arxiv.org/pdf/2507.00358v3#page=20>) · IEEE Transactions on Automatic Control Early Access, author manuscript arXiv 2507.00358v3 · Section 7, with Theorem 5 on p. 16, p. 20.

[Original formulation · July 2025 preprint, p. 31](<https://arxiv.org/pdf/2507.00358v1#page=31>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-250) · [All questions](../../../README.md)
