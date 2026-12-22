# Can a sampling-based semi-bandit exploit correlations in the reward noise?

FRL-356 · Revision 1 · Open question · Posed 3 Jul 2024 · [FrontierRL](https://frontierrltheory.com/questions/frl-356.html)

Exploration › Combinatorial semi-bandits · Correlated item rewards · Expected regret

Choosing a subset of items reveals the reward of each selected item. Efficient sampling methods adapt to individual reward variances. Confidence-bound methods can exploit how the item rewards fluctuate together.

## Formulation

There are d base items and a fixed family A of feasible subsets of size at most m≥5, with each item appearing in some subset. At round t a reward vector Y_t is drawn independently of past play and the current decision, with common unknown mean μ and covariance Σ, and known bounds |Y_t,i|≤B_i/2. The learner receives the sum of rewards of its chosen subset and observes those item coordinates. Write R_T for the cumulative mean-reward shortfall. Access to A is through a linear maximization oracle. After at most O(d²) initialization rounds, each round draws a score vector from a history-dependent distribution using polynomial work in d and T, and plays the subset returned by a single oracle call on that vector.

$$
\mathbb E[R_T]=\widetilde O\left(\sqrt{T\sum_{i=1}^d\max_{a\in\mathcal A:i\in a}\sum_{j\in a}(\Sigma_{ij})_+}\right)
$$

Can this sampling-based method attain the leading gap-free covariance-dependent rate of OLS-UCB-C for all unknown admissible reward laws? Here (z)_+ is max(z,0). The displayed benchmark and linear-oracle restriction are editorial. Logarithms in d, m and T are suppressed. The leading constant is universal. Any additive remainder must be bounded by a universal polynomial in d, m and max_i B_i times a common o(√T) function of T, uniformly over feasible families, gaps and unknown reward laws.

## What the evidence establishes

- **Zhou et al. · Dec 2024** · [Theorem 1 and Appendix E.4, p. 35, p. 5](<https://proceedings.neurips.cc/paper_files/paper/2024/file/3640a1997a4c9571cea9db2c82e1fc35-Paper-Conference.pdf#page=5>) — OLS-UCB-C achieves the displayed leading asymptotic covariance-dependent rate with deterministic nonlinear confidence-bound maximization over feasible subsets.
- **Zhou et al. · Dec 2024** · [Theorem 3, p. 7](<https://proceedings.neurips.cc/paper_files/paper/2024/file/3640a1997a4c9571cea9db2c82e1fc35-Paper-Conference.pdf#page=7>) — COS-V maximizes a vector of sampled scores and obtains gap-free regret proportional, up to logarithmic factors, to the square root of m times T times the sum of the item variances.
- **Kim et al. · 11 Jul 2026** · [Theorem 3 and Algorithm 3, p. 7](<https://arxiv.org/pdf/2510.21431v2#page=7>) — In the 2026 revised preprint, the covariance-dependent asymptotic rate is preserved with fewer oracle calls. The oracle still maximizes a nonlinear confidence-bound index.

An algorithm using a stronger nonlinear optimization oracle over the feasible subsets would leave the score-sampling question unanswered.

## Source

Julien Zhou, Pierre Gaillard, Thibaud Rahier, Houssam Zenati, Julyan Arbel · [Towards Efficient and Optimal Covariance-Adaptive Algorithms for Combinatorial Semi-Bandits](<https://proceedings.neurips.cc/paper_files/paper/2024/file/3640a1997a4c9571cea9db2c82e1fc35-Paper-Conference.pdf#page=7>) · NeurIPS 2024 · Section 3.2, Novel variance-dependent bound, p. 7.

[Original sampling covariance question · July 2024 preprint, p. 7](<https://arxiv.org/pdf/2402.15171v2#page=7>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-356) · [All questions](../../../README.md)
