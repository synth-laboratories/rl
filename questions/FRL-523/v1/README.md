# Which tied actions keep positive probability under softmax gradient flow?

FRL-523 · Revision 1 · Open question · Posed 3 Jul 2026 · [FrontierRL](https://frontierrltheory.com/questions/frl-523.html)

Optimization › Policy gradient · Exact finite-action softmax gradient flow · Limiting action probabilities

Two behaviors can earn the same highest reward and still generalize differently. How does the starting mixture determine which behaviors retain weight after exact gradient training?

## Formulation

Fix N ≥ 3 components with real expected rewards rᵢ that stay constant throughout training. Let S* be the set of components with the largest reward. Require at least two optimal components and at least one strictly suboptimal component. Start from arbitrary finite logits η(0) ∈ ℝᴺ, with one free logit per component. At time t the mixture weights w(t) are the softmax of η(t). The objective J is the weighted mean of the rewards. Use continuous-time ascent on the full Euclidean gradient of J in the logits, with no regularizer or sampling noise.

$$
w_i(t)=\frac{e^{\eta_i(t)}}{\sum_j e^{\eta_j(t)}},\qquad \dot\eta(t)=\nabla_\eta\sum_i r_iw_i(t),\qquad w^\infty=\lim_{t\to\infty}w(t)
$$

Characterize the limit for every admissible reward vector and finite initialization. The characterization should identify the optimal components with positive limiting weight and give their limiting masses. In the reciprocal coordinates of Remark A.5, determine which optimal components have exp(−ηᵢ(t)) tending to zero and which have positive limits.

## What the evidence establishes

- **Barzdukas et al. · 3 Jul 2026** · [Proposition 2.1, p. 4](<https://arxiv.org/pdf/2607.03478v1#page=4>) — Every suboptimal weight tends to zero. For two optimal components with different initial weights, the larger-to-smaller weight ratio is strictly increasing. The proposition leaves the limit of that ratio unspecified.
- **Mei et al. · 2 Jun 2022** · [Lemma 3, equation (67), and §3.2.1 on p. 5, p. 13](<https://arxiv.org/pdf/2005.06392v3#page=13>) — The bandit gradient inequality for nonunique optima uses the combined probability of all optimal actions. The resulting objective-value analysis leaves their individual limiting probabilities undetermined.
- **Walton · 20 Jul 2020** · [Theorem 1 and the softmax ODE on p. 1, p. 2](<https://arxiv.org/pdf/2007.10297v1#page=2>) — The same deterministic bandit flow, up to a positive time scale, admits a cumulative-regret analysis from uniform weights. The theorem addresses aggregate reward shortfall.
- **Agarwal et al. · Feb 2021** · [Theorem 10, p. 17](<https://jmlr.org/papers/volume22/19-736/19-736.pdf#page=17>) — For discrete tabular softmax ascent with sufficient coverage, all state values converge to their optimal values under the stated step bound. Equal-valued policies can have different limiting action probabilities.

The question concerns exact continuous Euclidean ascent for a fixed reward vector. Natural-gradient replicator flow, sampled updates and entropy-regularized updates have their own selection dynamics. Components can tie in training reward and still behave differently on a new task.

## Source

Jou Barzdukas, Jack Peck, Julian Schulz, Paulius Rauba, Steven Basart, Lennie Wells · [Demonstrating Generalization Failures via Mixtures of Conditional Policies](<https://arxiv.org/pdf/2607.03478v1#page=20>) · arXiv 2607.03478v1 · Appendix A.3, Remark A.5, p. 20.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-523) · [All questions](../../../README.md)
