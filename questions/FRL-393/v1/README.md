# Can one-entry average-reward Q-learning retain an inverse-linear residual rate?

FRL-393 · Revision 1 · Open question · Posed 5 Nov 2026 · [FrontierRL](https://frontierrltheory.com/questions/frl-393.html)

Optimization › Average-reward learning · Asynchronous tabular · Bellman span residual

Relative value iteration learns action values for long-run average reward. Can an update of just one table entry at a time achieve the same convergence order as a whole-table update?

## Formulation

Take a finite weakly communicating average-reward MDP. Its states partition into a closed set in which any state is reachable from any other under some stationary policy, and a possibly empty set of states transient under every stationary policy. Rewards r(s,a,s′) lie in [0,1]. Let BQ(s,a)=E[r(s,a,S′)+max_b Q(S′,b) | s,a]. At each step k≥1, draw a state-action pair independently from a fixed full-support distribution, then draw an independent successor from the corresponding transition kernel conditional on that pair. Write N_k(s,a) for the count of this pair up to and including step k. Starting from a fixed Q₀, update only the drawn pair (s,a) by adding c/(N_k(s,a)+h) times r(s,a,S′)+max_b Q_{k−1}(S′,b)−Q_{k−1}(s,a)−f(Q_{k−1}), where f is the arithmetic mean of the entries of its argument and h is an integer at least max(1,c). Write sp for the maximum minus minimum entry.

$$
\mathbb E[\operatorname{sp}(BQ_n-Q_n)^2]=O(n^{-1})
$$

For every fixed MDP and sampling distribution in this class, can positive constants c and h be chosen, independently of n, so that the bound holds for each fixed finite initialization? The implicit constant may depend on the instance, sampling distribution, tuning and initialization. The full-support independent coordinate sampling, harmonic local steps and mean normalization specify a concrete version of the authors' asynchronous question. Each update consumes one simulator transition.

## What the evidence establishes

- **Kar et al. · 5 Nov 2026** · [Theorem 1, case (ii), and proof on PDF page 18, p. 7](<https://arxiv.org/pdf/2611.07676v1#page=7>) — Theorem 1 reports that suitable harmonic steps in synchronous RVI Q-learning give an inverse-linear mean-square Bellman span residual for each fixed finite weakly communicating MDP.
- **Wan et al. · 29 Aug 2024** · [Theorem 3.2, p. 15](<https://arxiv.org/pdf/2408.16262v1#page=15>) — The asynchronous RVI update converges almost surely to a solution subset under coverage, asynchrony and step-size conditions, including the weakly communicating class where differential values may be nonunique.
- **Chen et al. · 29 Jan 2026** · [Theorems 5.1 and 5.2, p. 11](<https://arxiv.org/pdf/2601.21301v1#page=11>) — With the stronger assumption of a state reachable from every initial state under every stationary deterministic policy, lazy-dynamics variants achieve inverse-square accuracy sample bounds for span error on the behavior recurrent class.

The sampling process is a resettable simulator with one state-action observation per update, including pairs at transient states.

## Source

Avik Kar, Siddharth Chandak, Rahul Singh, Shalabh Bhatnagar · [O(1/n) Convergence Rate for RVI Q-Learning](<https://arxiv.org/pdf/2611.07676v1#page=19>) · arXiv 2611.07676v1 · Section 5, Conclusion, last paragraph, p. 19.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-393) · [All questions](../../../README.md)
