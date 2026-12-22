# Can a continuing learner attain both exact logarithmic and minimax regret?

FRL-384 · Revision 1 · Open question · Posed Nov 2024 · [FrontierRL](https://frontierrltheory.com/questions/frl-384.html)

Exploration › Instance-dependent exploration · Communicating average reward · Expected regret

Some environments reward targeted information gathering, while others demand broad exploration. Can one algorithm achieve the best leading regret constant in each fixed model and also protect itself from the worst models at moderate interaction budgets?

## Formulation

Consider finite communicating average-reward MDPs M with S states and A actions. Transitions P and Bernoulli means r(s,a) in (0,1) are unknown, and rewards and successors are conditionally independent at each pair x=(s,a). The learner sees one continuing trajectory from any initial state and has no simulator or prior bias-span bound. Write g* for the optimal gain, b* for the optimal bias (the pointwise maximum of the Cesàro biases of gain-optimal stationary policies), B=max(1,span(b*)), and R_M(T)=Tg*−E[∑ₜrₜ] for expected regret. Let K*(M) be the information-and-navigation lower-bound constant of Boone and Maillard’s Theorem 3 in the unrestricted communicating Bernoulli model class.

$$
\limsup_{T\to\infty}\frac{R_M(T)}{\log T}\le K^*(M),\qquad R_M(T)\le\widetilde O\!\left(\sqrt{BSAT}+(BSA)^c\right)
$$

Can the same anytime learner satisfy both bounds, for every instance and initial state, for every integer T≥1 in the second bound, with a positive universal c and universal constants and logarithmic factors in B,S,A,T? K* is the infimum of the weighted Bellman gaps g*+b*(s)−r(s,a)−P(s,a)b* over nonnegative invariant state-action flows constrained to gather at least one unit of total KL information against every confusing model. Such alternatives belong to the same communicating Bernoulli model class, dominate the true row laws, agree on all pairs recurrent under some gain-optimal policy and share no gain-optimal stationary policy. The authors conjecture incompatibility. The polynomial burn-in, logarithmic factors and span clipped at one specify a weaker editorial target.

## What the evidence establishes

- **Boone & Maillard · 22 Jan 2025** · [Theorem 3, p. 10](<https://arxiv.org/pdf/2501.13013v1#page=10>) — For learners whose regret on every model grows more slowly than every positive power of time, the asymptotic logarithmic coefficient must account for navigation and information about confusing models.
- **Boone & Zhang · Dec 2024** · [Theorem 1 (informal statement), p. 2](<https://proceedings.neurips.cc/paper_files/paper/2024/file/2f0bb736ccc8551ef5bcc9165c2a4d9e-Paper-Conference.pdf#page=2>) — For weakly communicating models, a priorless version achieves a bias-span minimax leading order when the model’s optimal bias span is at most T^(1/5), plus a lower-order term in time that can be absorbed into polynomial burn-in.
- **Boone · 23 May 2025** · [Theorem 7 (claimed bound), p. 21](<https://arxiv.org/pdf/2505.18064v1#page=21>) — ECoE* is reported to attain the exact logarithmic regret coefficient in the Bernoulli strong-product model class. The printed schedule (18) takes the uniformity parameter proportional to 1/log log m and the convexification parameter proportional to 1/log m. This is incompatible with Assumption 6 (A5) on p. 60, which requires the former to be little-o of the latter. The stated proof therefore needs clarification.
- **Garivier et al. · Jun 2022** · [Theorems 3 and 4, p. 11](<https://jmlr.org/papers/volume23/20-717/20-717.pdf#page=11>) — One anytime algorithm attains both optimal worst-case and exact leading logarithmic expected regret in stochastic multi-armed bandits, the single-state case.

Both guarantees concern one learner in the same stochastic model class under the average-gain criterion.

## Source

Victor Boone, Odalric-Ambrym Maillard · [The regret lower bound for communicating Markov Decision Processes](<https://arxiv.org/pdf/2501.13013v1#page=35>) · arXiv 2501.13013v1 · Section 8, best-of-both-worlds conjecture, p. 35.

[Earlier discussion · Victor Boone’s 2024 dissertation, p. 140](<https://victor-boone.github.io/assets/pdf/VBOONE-manuscript-v1.1.pdf#page=140>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-384) · [All questions](../../../README.md)
