# Can a Gaussian approximate convex-set probabilities of the last Q-learning iterate?

FRL-392 · Revision 1 · Open question · Posed 14 Sept 2026 · [FrontierRL](https://frontierrltheory.com/questions/frl-392.html)

Optimization › Distributional convergence · Asynchronous tabular · Convex-set Gaussian distance

A fixed learning rate leaves the Q-learning estimate fluctuating around its optimum. How accurately can a Gaussian law describe the probability of the last estimate falling in any convex region?

## Formulation

Take a finite discounted MDP with discount γ in (0,1), deterministic rewards r(s,a) in [0,1], and a unique best action at each state for the optimal table Q*. A fixed full-support behavior policy induces an irreducible, aperiodic state chain. From a fixed state and table, use Q_{t+1}=Q_t+αF(X_t,Q_t), with X_t=(S_t,A_t,S_{t+1}) and F((s,a,s′),Q)=e_{s,a}[r(s,a)+γ max_b Q(s′,b)−Q(s,a)]. Here e_{s,a} is the basis vector for the visited entry. Let L be the Jacobian of the stationary mean of F at Q*, and Σ the long-run covariance of F(X_t,Q*) in stationarity, assumed positive definite. Let V solve LV+VLᵀ+Σ=0. In each run of n transitions use the fixed step α_n=c log(n)/n, with c sufficiently large.

$$
\sup_{C\,\mathrm{convex}}|\Pr((Q_n-Q^*)/\sqrt{\alpha_n}\in C)-\Pr(Z\in C)|=O(\sqrt{\log n/n}),\ Z\sim N(0,V)
$$

For every fixed MDP, behavior policy and initialization satisfying these conditions, does there exist c₀ such that the bound holds for each fixed c≥c₀ for all sufficiently large n? The supremum is over Borel convex subsets of the table space. Constants may depend on the instance, initial table and c. The clock-tuned rate, nonsingular covariance condition and focus on Q-learning specify a concrete version of the authors’ proposed convex-set extension.

## What the evidence establishes

- **Zhang & Xie · 14 Sept 2026** · [Corollary 1 and comparison, with Corollary 4 on PDF page 22, p. 13](<https://arxiv.org/pdf/2609.14922v1#page=13>) — The source obtains the target order for the raw iterate in Wasserstein-2 distance. Corollary 4 proves the stationary Gaussian bound for asynchronous no-tie Q-learning and applies Corollary 1 to its raw iterates.
- **Wei et al. · Dec 2025** · [Theorem 3.5, p. 7](<https://papers.nips.cc/paper_files/paper/2025/file/7aae9e3ec211249e05bd07271a6b1441-Paper-Conference.pdf#page=7>) — For strongly convex stochastic gradient descent on independent data, an optimal normal approximation in convex-set probability has been obtained.
- **Liu · 15 Nov 2026** · [Theorem 3.1 (restated for proof), with Conclusion on pp. 14–15, p. 23](<https://arxiv.org/pdf/2611.19850v1#page=23>) — A later analysis obtains a Wasserstein-1 bound of order n^(−1/4) using Polyak–Ruppert averages with suitable polynomially decaying step sizes for asynchronous Q-learning. It identifies the last-iterate normal approximation as a remaining direction.
- **Butyrin et al. · 9 Dec 2025** · [Theorem 4, p. 6](<https://arxiv.org/pdf/2508.07928v2#page=6>) — Last-iterate convex-set Gaussian approximation rates under Markov noise are known for linear two-timescale stochastic approximation with diminishing step sizes.

The target describes a single final iterate with constant steps within each run, in the differentiable regime of Q-learning.

## Source

Yixuan Zhang, Qiaomin Xie · [Steady-State Convergence of Stochastic Approximation](<https://arxiv.org/pdf/2609.14922v1#page=13>) · arXiv 2609.14922v1 · Section 4.1, Comparison with Prior Work after Corollary 1, p. 13.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-392) · [All questions](../../../README.md)
