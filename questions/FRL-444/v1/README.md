# Can stochastic PPO with reverse KL retain its high-probability learning rate?

FRL-444 · Revision 1 · Open question · Posed 9 Dec 2026 · [FrontierRL](https://frontierrltheory.com/questions/frl-444.html)

Optimization › Clipped policy optimization · Discounted tabular MDP · Last-iterate sample complexity

A recent analysis establishes last-iterate convergence for PPO with a reference-to-policy KL penalty. The policy-to-reference KL penalty used in many applications needs a different way to keep the stochastic iterates well behaved.

## Formulation

In a finite γ-discounted MDP take bounded rewards, a full-support initial state law u, full-support reference policy q and fixed λ strictly positive. Use tabular softmax logits initialized at a policy equal to q. Optimize J(π), the expected discounted sum of stage rewards r(s,a)−λ KL(π(·|s)∥q(·|s)) from u. At outer iteration n freeze πₙ. Draw N independent base state-action pairs from its normalized discounted occupancy and a bounded unbiased geometric-horizon estimate of each frozen regularized advantage, using the restartable simulator in §4.3 and Appendix E.5, Algorithm 4. Reuse this batch in E complete, independently uniformly reshuffled passes of M equal minibatches. Each generalized-gradient update is for the minibatch average of the min of the raw and clipped likelihood ratios times the frozen advantage estimate, minus the exact statewise reverse KL penalty at each sampled state, all scaled by 1/(1−γ). Fix E,M≥2, the clipping thresholds and use equal inner steps within each pass.

$$
\Pr[J^*-J(\pi_{T+1})\le\epsilon]\ge1-\delta,\qquad TN=\widetilde O(\epsilon^{-1})
$$

Can the same actor-only algorithm take a sufficiently small positive constant total stepsize per outer iteration (hence equal stepsize S/(EM) per minibatch), T of order log(1/ε) and a suitable batch size N, and return an ε-optimal final policy with the displayed confidence guarantee for every ε,δ in (0,1)? Here J* is the maximum regularized discounted return. The sample order hides logarithms in 1/ε and 1/δ, with constants depending on the fixed model parameters, clipping, λ, u, q and E,M. This is the reverse-KL extension of Corollary 16 for its random-reshuffling branch, with the same sampling and initialization conventions.

## What the evidence establishes

- **Dai et al. · 9 Dec 2026** · [Corollary 16, p. 6](<https://arxiv.org/pdf/2612.14570v1#page=6>) — For the forward-KL version initialized at the reference policy, Corollary 16 obtains the stated sample order with high probability using a constant total stepsize and logarithmically many outer iterations. The expected transition count has a further horizon factor. Proposition 8 (p. 4) explicitly excludes pure reverse KL from its extension to coercive regularizers.
- **Dai et al. · 12 Sept 2026** · [Theorem 4.7, p. 28](<https://arxiv.org/pdf/2512.16565v2#page=28>) — The revised deterministic analysis establishes global linear convergence of reverse-KL PPO-Clip from any finite softmax logits, using a trajectory-wide interiority bound.
- **Döring et al. · 3 Feb 2026** · [Theorem 6.2, p. 9](<https://arxiv.org/pdf/2602.03386v1#page=9>) — A separate analysis of unregularized PPO with random reshuffling gives a bound on expected stationarity and explicitly controls the bias induced by repeated surrogate steps.

Removing sample reuse, changing the clipping rule or adding a forward-KL barrier changes the mathematical problem.

## Source

Qiming Dai, Yin Liu, Zaiwen Wen · [High-Probability Global Convergence of Stochastic PPO-Clip with Regularized Policy Objectives](<https://arxiv.org/pdf/2612.14570v1#page=7>) · arXiv 2612.14570v1 · §6, conclusion, p. 7.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-444) · [All questions](../../../README.md)
