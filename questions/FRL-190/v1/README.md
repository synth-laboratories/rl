# Can independent learners match coordinated learning under a shared budget?

FRL-190 · Revision 1 · Open question · Posed 27 Feb 2024 · [FrontierRL](https://frontierrltheory.com/questions/frl-190.html)

Learning theory › Constrained multi-agent learning · Markov potential games · Episodes to approximate Nash

Players can share a cost budget while learning only from their own experience. Can they find a profile that respects the budget about as quickly as coordinated learners?

## Formulation

Take a finite Markov potential game with a fixed start law and a positive stopping probability at every state and joint action. The potential matches unilateral changes in expected total loss from each start state. Players use stationary product policies. Each observes the common state, its own action and loss, and the common stage cost. Assume strictly feasible initialization, uniform Slater slack for the proximal constraints and finite state-visitation mismatch. Players can synchronize and share the common random update index. Let G(π) be the largest loss reduction from a unilateral stationary deviation that satisfies the common cost bound with the other policies fixed.

$$
\exists t:\quad\mathbb E[V_c(\pi^{(t)})]\le\alpha,\quad\mathbb E[G(\pi^{(t)})]\le\epsilon,\qquad N_{\rm ind}(\epsilon)=\widetilde O(\epsilon^{-5}).
$$

Ask whether the independent episode count can be improved from the reported order ε⁻⁷ to the coordinated order ε⁻⁵, with other game parameters fixed. The target follows the source’s best-iterate expectation guarantee. The expectations include training randomness. For an infeasible realized profile, define G using the same feasible-deviation gains with zero included in the maximum as an editorial convention. No observable rule for identifying the best iterate is required.

## What the evidence establishes

- **Jordan et al. · May 2024** · [Theorem 2, with Lemma 5 and the proof on pp. 21–23, p. 8](<https://proceedings.mlr.press/v238/jordan24a/jordan24a.pdf#page=8>) — The theorem reports an approximate constrained equilibrium in expectation at some visited iterate after order ε⁻⁷ episodes up to logarithms and game factors. Lemma 5 bounds expected total cost.
- **Alatur et al. · 13 Jun 2023** · [Corollary 2, continued from p. 9, p. 10](<https://arxiv.org/pdf/2306.07749v1#page=10>) — With centrally coordinated unilateral updates and stronger information for initializing safe exploration, a finite-horizon method achieves order ε⁻⁵ samples without a generative model. The same preprint gives order ε⁻³ with generative access on p. 9.
- **Mao et al. · Jul 2022** · [Contribution 2 and Section 4, p. 2](<https://proceedings.mlr.press/v162/mao22a/mao22a.pdf#page=2>) — An independent algorithm using variance reduction achieves order ε⁻⁴⋅⁵ episodes up to logarithms for unconstrained Markov potential games.
- **Feng et al. · Apr 2025** · [Theorems 2–3, with Appendix B on p. 8, p. 5](<https://ojs.aaai.org/index.php/AAAI/article/download/33821/35976#page=5>) — A primal-dual method attains order ε⁻⁵ using a centralized Nash oracle and a sampled mixture of iterates. Its guarantee tolerates expected positive constraint violation of order ε.

The comparison evaluates a visited stationary profile in expectation and leaves safety during training and feasibility of each realized profile as separate requirements.

## Source

Philip Jordan, Anas Barakat, Niao He · [Independent Learning in Constrained Markov Potential Games](<https://proceedings.mlr.press/v238/jordan24a/jordan24a.pdf#page=8>) · AISTATS 2024 · Remark 2 and Section 6, p. 8.

[Original formulation · February 2024 preprint, p. 8](<https://arxiv.org/pdf/2402.17885v1#page=8>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-190) · [All questions](../../../README.md)
