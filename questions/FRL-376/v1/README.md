# Can a learner ration reward queries without knowing reward sparsity?

FRL-376 · Revision 1 · Open question · Posed 5 Feb 2021 · [FrontierRL](https://frontierrltheory.com/questions/frl-376.html)

Learning theory › Sparse reward queries · Tabular episodic MDP · Regret and prefix budget

A learner sees its entire trajectory but has a limited budget for asking what reward it earned at individual steps. Can it exploit sparse rewards even when it does not know how many state-action-stage triples can yield a positive reward?

## Formulation

Consider an unknown H-stage tabular MDP with S states, A actions, fixed stage-dependent transitions and reward laws on [0,1]. Reward draws are independent of transitions given the visited stage, state and action. At episode t an adversary selects the initial state using the previous history, and the learner observes it and chooses a time-dependent Markov policy. After observing its trajectory, the learner may request the actual individual reward for each visited triple once at unit cost. By query time it learns the nondecreasing positive integer cumulative budget B(t), chosen adaptively without the current hidden reward draws. Through t it may never exceed B(t). Let m count stage-state-action triples with strictly positive mean reward. Neither m nor its support is supplied. Regret R_T sums the policy value gaps at the observed starts.

$$
R_T=\widetilde O\!\left(\sqrt{SAH^3T}+H^3S^2A+\sum_{t=1}^T\left[H\sqrt{m/B(t)}+SAH^2/B(t)\right]\right)
$$

Can one anytime learner, knowing S, A, H and δ, satisfy this bound on a single event of probability at least 1−δ for every T ≥ 1, and satisfy the query budget almost surely for every T? The displayed benchmark is the sparsity-sensitive rate in the published Theorem 5. The authors ask for adaptation without the sparsity bound used there. The count m includes all positive-mean triples regardless of magnitude, and logarithmic factors are suppressed.

## What the evidence establishes

- **Efroni et al. · Jul 2021** · [Theorem 5 and Section 5.3 (arXiv v2 pp. 45, 49, 51), p. 7](<https://proceedings.mlr.press/v139/efroni21a/efroni21a.pdf#page=7>) — Confidence-budget matching achieves the displayed guarantee when supplied an upper bound on the support size of positive mean rewards. The reward-query threshold depends on this bound. Lemma 22 in arXiv v2 gives the almost-sure cumulative budget property.
- **Zhang et al. · 29 Apr 2025** · [Theorem 1, equation (8), p. 5](<https://arxiv.org/pdf/2307.13586v4#page=5>) — With every step reward observed, an optimistic model-based algorithm obtains the minimax square-root regret rate up to logarithms without a burn-in term. Its model uses an independently drawn initial state in each episode and has no query constraint.
- **Kong & Yang · Nov 2022** · [Theorem 2 (continued), p. 8](<https://papers.neurips.cc/paper_files/paper/2022/file/476c289f685e27936aa089e9d53a4213-Paper-Conference.pdf#page=8>) — A learner that explores first and then queries an expert can produce a near-optimal policy using a number of feedback queries controlled by the reward-class complexity and expert margin. That PAC setting permits an exploration phase before querying and has a margin assumption.
- **Zhang et al. · 8 Nov 2026** · [Appendix D.2, Corollary 1, p. 22](<https://arxiv.org/pdf/2611.11091v1#page=22>) — For a fixed offline pool with retained labels, a greedy reward design reduces a reference-distribution uncertainty potential as the label budget increases. The pool and its coverage are fixed before querying.

Observing a total trajectory return, receiving all step rewards, or having a lower bound on positive mean rewards changes the feedback or adaptivity problem.

## Source

Yonathan Efroni, Nadav Merlis, Aadirupa Saha, Shie Mannor · [Confidence-Budget Matching for Sequential Budgeted Learning](<https://proceedings.mlr.press/v139/efroni21a/efroni21a.pdf#page=9>) · ICML 2021 · Section 7, Adaptivity to structure, p. 9.

[Original formulation · February 2021 preprint, p. 9](<https://arxiv.org/pdf/2102.03400v1#page=9>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-376) · [All questions](../../../README.md)
