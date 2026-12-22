# Can one-step Q-learning converge under a nonlinear average-risk objective?

FRL-397 · Revision 1 · Open question · Posed 22 Mar 2025 · [FrontierRL](https://frontierrltheory.com/questions/frl-397.html)

Optimization › Risk-aware stochastic approximation · Average-risk tabular control · Almost-sure convergence

Utility-based shortfall risk (UBSR) gives extra weight to costly outcomes. Can a simple one-sample Q-learning rule with a nonlinear loss approach the long-run risk optimum?

## Formulation

Use a finite MDP with state and action sets, bounded deterministic costs c(x,a), and transition kernel P. Assume every stationary policy induces an irreducible chain and a common state has positive one-step probability from every pair. Follow a single trajectory under a fixed stationary behavior policy with positive probability for every action. Take a convex loss ℓ with ℓ(0)=0 and all secant slopes in [m,L], where m is positive and at most L. Let f(Q) be the mean of the table. From any initial state and finite Q₀, at visit n to (x,a) observe X′ from P(·|x,a), set δ=c(x,a)+min_b Qₙ(X′,b)−f(Qₙ)−Qₙ(x,a), and add ℓ(δ)/Nₙ(x,a) to that entry alone. The visit count Nₙ includes the current visit.

$$
\Pr\!\left(\lim_{n\to\infty}\|Q_n-Q^*\|_\infty=0\right)=1
$$

Does the table converge almost surely on every such instance? Q★ is the unique normalized solution of E[ℓ(c(x,a)+min_b Q★(X′,b)−f(Q★)−Q★(x,a))|x,a]=0 for all pairs, and f(Q★) is the optimal average risk. This specializes the authors’ asynchronous update to fixed full-support behavior, table-mean reference and harmonic local steps, chosen as explicit editorial conventions.

## What the evidence establishes

- **Wang & Delage · Dec 2025** · [Theorems 4.5 and 4.10, p. 7](<https://proceedings.neurips.cc/paper_files/paper/2025/file/cff98e0b76e05fd1df5c9256724b3af1-Paper-Conference.pdf#page=7>) — A synchronous Q-learning update with unbiased multilevel Monte Carlo estimates converges almost surely under the stated strong ergodicity, loss slopes, homogeneous reference and Robbins–Monro conditions. It resamples each state-action pair.
- **Wang & Delage · Dec 2025** · [Theorem 3.4, p. 6](<https://proceedings.neurips.cc/paper_files/paper/2025/file/cff98e0b76e05fd1df5c9256724b3af1-Paper-Conference.pdf#page=6>) — Relative Q-value iteration with the transition model has a unique normalized fixed point giving the optimal average risk.
- **Shen et al. · 23 Jan 2014** · [Theorem 3.2, p. 9](<https://arxiv.org/pdf/1311.2097v3#page=9>) — A loss-transformed one-step Q-learning rule converges almost surely for a discounted risk-sensitive objective under positive bounded utility slopes and standard visit-wise learning-rate conditions.
- **Abounadi et al. · Jan 2001** · [Theorem 3.5, with Lemma 3.8 on p. 11, p. 9](<https://www.mit.edu/~dimitrib/q_learn.pdf#page=9>) — For expected average cost, relative-value Q-learning with simulator draws converges almost surely under the common recurrent state, reference-function and balanced asynchronous-clock conditions, with a homogeneous reference securing boundedness.

Repeated transition samples at a chosen state-action pair or discounting future costs changes the update or its objective.

## Source

Weikai Wang, Erick Delage · [Planning and Learning in Average Risk-aware MDPs](<https://proceedings.neurips.cc/paper_files/paper/2025/file/cff98e0b76e05fd1df5c9256724b3af1-Paper-Conference.pdf#page=8>) · NeurIPS 2025 · Section 4.3, immediately after Equation (4.3), p. 8.

[Original question · March 2025 preprint, Section 6, pp. 11–12](<https://arxiv.org/pdf/2503.17629v1#page=12>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-397) · [All questions](../../../README.md)
