# Can values for different goals reveal the transition law?

FRL-156 · Revision 1 · Conjecture · Posed 19 Jun 2026 · [FrontierRL](https://frontierrltheory.com/questions/frl-156.html)

Representation learning › Model identifiability · Continuous-state MDPs · Exact kernel recovery

Exact action values for a family of Gaussian rewards can reveal the transition law when the same policy pursues every goal. Does this still work when the policy changes with the goal?

## Formulation

Take a fully observed continuing MDP on a Borel state space S⊆ℝᵈ with measurable action space A, discount γ∈[0,1), and an unknown stochastic kernel P(·|s,a) shared across all goals. Fix a positive σ and a goal set G⊆ℝᵈ with nonempty interior. The reward on arriving at x is r_g(x)=exp(−‖x−g‖²/(2σ²)). For every state s, first action a and goal g, the observer knows the exact discounted action value obtained by taking a at s and then following the known measurable stationary policy π(·|s,g). Two candidate kernels are compared using the same policy, goals, rewards and discount.

$$
\bigl[Q_P^\pi(s,a,g)=Q_{\widetilde P}^\pi(s,a,g)\ \forall(s,a,g)\bigr]\ \Longrightarrow\ P=\widetilde P
$$

For every such goal-conditioned policy, must agreement of the numerical action values imply equality of the two transition laws at every state and action? The choice of Gaussian rewards without termination is a specialization of the authors’ stated extension. Action values are supplied even for first actions the given policy never chooses.

## What the evidence establishes

- **Letcher et al. · 19 Jun 2026** · [Theorem 6 and Appendix D.3.1, p. 33](<https://arxiv.org/pdf/2606.21173v1#page=33>) — For a goal-independent policy and continuation rule, Gaussian rewards identify a stochastic kernel. A goal set with nonempty interior or a countable set dense in an open set suffices.
- **Letcher et al. · 19 Jun 2026** · [Appendix C.4, Proposition 8, p. 27](<https://arxiv.org/pdf/2606.21173v1#page=27>) — For finite state and action spaces, almost every sufficiently large tuple of Gaussian goals determines the kernel when the policy for each slot is set before choosing the goals. The result also covers optimal policies.
- **Lin et al. · 6 Dec 2026** · [Sections 6.2 and 7.2, Proposition 2, p. 12](<https://arxiv.org/pdf/2612.02901v2#page=12>) — With finite candidate supports, Lin and colleagues characterize when frozen action-value functions identify a transition row. The criterion includes normalization of the row probabilities.
- **Grimm et al. · Dec 2020** · [Proposition 2, p. 5](<https://papers.nips.cc/paper/2020/file/3bb585ea00014b0e3ebe4c6dd165a358-Paper.pdf#page=5>) — Grimm and colleagues bound the dimension of the indistinguishable set in finite models. Full sets of independent policies and test functions reduce it to a single transition kernel.

Giving the observer only optimal action labels, approximate values or values at states reached by the policy changes the available information.

## Source

Alistair Letcher, Mattie Fellows, Alexander D. Goldie, Jonathan Richens, Jakob N. Foerster, Oliver Richardson · [Inverting the Bellman Equation: From Q-Values to World Models](<https://arxiv.org/pdf/2606.21173v1#page=10>) · arXiv 2606.21173v1 · Section 7, Limitations, and Appendix D.3.1, Theorem 6 on p. 33, p. 10.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-156) · [All questions](../../../README.md)
