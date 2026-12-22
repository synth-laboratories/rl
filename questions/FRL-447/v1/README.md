# Does Monte Carlo policy iteration with a fixed learning rate settle into a stationary law?

FRL-447 · Revision 1 · Open question · Posed 27 Mar 2020 · [FrontierRL](https://frontierrltheory.com/questions/frl-447.html)

Optimization › Monte Carlo control · Tabular discounted MDP · Stationary iterate law

Monte Carlo policy iteration can update its greedy policy after every round of noisy return estimates. With a fixed learning rate, the estimates may keep changing even if their probability distribution stabilizes.

## Formulation

Take a finite MDP with finite state and action spaces, rewards in [0,R_max] and discount γ in [0,1). Fix an ordering of actions at each state for greedy ties and a learning rate α in (0,1). Given the table Q_n, choose its greedy policy π_n. Conditional on the past, independently for each initial state-action pair (s,a), simulate a fresh trajectory starting with that pair and then following π_n. Let G_n(s,a) be its entire discounted return. Write Q_{n+1}=(1−α)Q_n+αG_n for the simultaneous update, and K_α for its Markov transition kernel on Q-tables. Let Q_0 have any law with finite first moment.

$$
\mathcal L(Q_n)\Rightarrow\nu_\alpha,\qquad\nu_\alpha K_\alpha=\nu_\alpha
$$

For every MDP, tie ordering and fixed α in the stated range, does there exist a stationary law ν_α to which Q_n converges weakly from every such initialization? The law can depend on the model, step size and tie ordering. Asking for a common invariant limit makes the authors’ distributional convergence question precise as an extension of their α=1 result.

## What the evidence establishes

- **Tsitsiklis · Jul 2002** · [Proposition 5, p. 13](<https://www.jmlr.org/papers/volume3/tsitsiklis02a/tsitsiklis02a.pdf#page=13>) — With Robbins–Monro diminishing step sizes, synchronous Monte Carlo policy iteration converges almost surely to the optimal action values. The constant-rate case is distinct.
- **Amortila et al. · Aug 2020** · [Theorem 6.1, p. 7](<https://proceedings.mlr.press/v108/amortila20a/amortila20a.pdf#page=7>) — At α=1, the sequence of greedy policies gives a finite-state Markov chain, and the Q-table laws converge to a unique stationary law.
- **Oliviers & Vinnicombe · 9 Jun 2026** · [Proposition 20, p. 25](<https://arxiv.org/pdf/2606.10580v1#page=25>) — With diminishing, comparable learning rates and the paper’s exploration and tie assumptions, initial-visit updates can converge almost surely to optimal action values when starts are uniform over actions within each state.
- **Chen · 14 Jun 2026** · [Theorem 1, p. 6](<https://arxiv.org/pdf/2606.15978v1#page=6>) — A 2026 preprint gives a positive-probability nonconvergence result for asynchronous state-value Monte Carlo policy iteration with fixed nonuniform state selection and scalar diminishing learning rates. That recursion differs from full simultaneous fixed-rate action-value updates.

Updating only sampled coordinates or decreasing the step size over training changes the recursion being studied.

## Source

Philip Amortila, Doina Precup, Prakash Panangaden, Marc G. Bellemare · [A Distributional Analysis of Sampling-Based Reinforcement Learning Algorithms](<https://proceedings.mlr.press/v108/amortila20a/amortila20a.pdf#page=8>) · AISTATS 2020, PMLR 108 · Section 6, final paragraph, p. 8.

[Original formulation · March 2020 preprint, p. 8](<https://arxiv.org/pdf/2003.12239v1#page=8>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-447) · [All questions](../../../README.md)
