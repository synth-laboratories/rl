# Can a posterior test learn the most efficient exploration policy?

FRL-342 · Revision 1 · Open question · Posed 19 Oct 2026 · [FrontierRL](https://frontierrltheory.com/questions/frl-342.html)

Exploration › Adaptive posterior exploration · Online episodic MDP · Logarithmic regret coefficient

A posterior sample can help decide when an episodic agent should explore. A remaining question is whether the agent can simultaneously learn which exploratory trajectories reveal information at the best possible regret cost.

## Formulation

Let M be an unknown finite episodic MDP with known legal actions, time-homogeneous transitions, Bernoulli rewards independent of the successor conditional on the state-action pair, known horizon H and fixed reset s₀. Every state is reachable before H. Use Algorithm 1 with independent Beta(1,1) and uniform Dirichlet priors and f(k)=(log(1+k))^α for fixed α∈(0,1). In each episode draw one posterior model. If the minimum state-action count is below √f(k) or the count of past exploration episodes is below f(k), play a fixed policy π₀ giving each legal action positive probability. Otherwise, if the posterior-sampled optimal policy has strictly lower value than the empirical optimal value in the empirical model at s₀, choose a randomized time-dependent Markov exploration policy using past episodes and learner randomness. In the remaining branch play the empirical optimal policy.

$$
\limsup_{K\to\infty}\frac{\mathbb E_M[R_K]}{\log K}\le \inf_{\pi:g_\pi>0}\sup_{M\prime\in\mathrm{Cnf}(M)}\frac{g_\pi}{I_\pi(M\prime)}
$$

Can one adaptive rule satisfy the displayed bound at every instance with a unique deterministic policy optimal from every start state, a nonempty confusing set and a finite positive benchmark? R_K sums the episode expected-value gaps from s₀, with K unknown to the agent. For π, the gap g_π is V*(s₀)−V^π(s₀) and I_π(M′) is the expected trajectory sum of D(M_{Zₜ}∥M′_{Zₜ}) in M, where Zₜ is the state-action pair, D is relative entropy and M_z is the joint reward and successor law. Confusing models dominate the true pair laws in the sense of absolute continuity, have disjoint globally optimal deterministic-policy sets and agree on all pairs visited with positive probability by a true optimal policy. Optimize over randomized time-dependent Markov policies. Omit zero-cost policies and read a zero denominator as +∞. Fix π₀ independently of M. Use reward mean 1/2 and uniform successor probabilities at unobserved pairs, and fixed tie-breaking, as editorial conventions. Theorem 1 interprets the benchmark as a lower bound for algorithms with subpolynomial expected regret at every model in the source class.

## What the evidence establishes

- **Boone et al. · 19 Oct 2026** · [Theorem 1, p. 4](<https://arxiv.org/pdf/2610.26029v1#page=4>) — Under the additional condition of subpolynomial expected regret at every model in the full class, the theorem supplies the asymptotic information lower bound at instances with a unique globally optimal policy.
- **Boone et al. · 19 Oct 2026** · [Theorem 2, p. 5](<https://arxiv.org/pdf/2610.26029v1#page=5>) — A fixed fully randomized exploration policy yields a logarithmic expected-regret bound. Its coefficient depends on that reference policy, and the lower-bound optimum may differ.
- **Dong & Ma · 12 Jun 2023** · [Theorems 5.1 and 5.2, p. 10](<https://arxiv.org/pdf/2206.02326v2#page=10>) — A likelihood-testing algorithm attains exact instance-optimal asymptotic regret in a general decision framework, including a tabular application with truncated Gaussian rewards. Its regret proof uses a different exploration and exploitation mechanism.
- **Boone et al. · 19 Oct 2026** · [Appendix E, OptExpl policy, p. 51](<https://arxiv.org/pdf/2610.26029v1#page=51>) — The experiments approximate the best exploration policy using confusing alternatives of the true MDP and the true optimal-policy occupancy. This is an oracle-informed reference policy for experiments, with no online adaptive guarantee.

The posterior test and both forced-exploration conditions are fixed. The exploration policy must be learned from the actual observations, with no true-model information supplied to the algorithm.

## Source

Victor Boone, Cyrille Kone, Waris Radji, Odalric-Ambrym Maillard, Dorian Baudry · [Towards instance-dependent regret optimality in Episodic MDPs with Posterior Sampling](<https://arxiv.org/pdf/2610.26029v1#page=9>) · arXiv 2610.26029v1 · Section 5, Conclusion and perspectives, second paragraph, p. 9.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-342) · [All questions](../../../README.md)
