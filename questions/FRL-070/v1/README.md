# Must greedy preference learning pay an exponential cost?

FRL-070 · Revision 1 · Open question · Posed 28 Oct 2025 · [FrontierRL](https://frontierrltheory.com/questions/frl-070.html)

Learning theory › Online preference learning · Regularized preference game · Cumulative regret

A greedy learner trains from comparisons between its current policy and a fixed reference. Its regret can grow logarithmically in the number of rounds for preference classes of bounded complexity. The bound has an exponential factor as the penalty for departing from the reference weakens.

## Formulation

Contexts are independent draws from a fixed law. The learner observes Bernoulli comparisons from a known finite class P of size N. Reversing the pair gives complementary win probabilities. On a finite action set the reference assigns positive mass to every action. Algorithm 1 starts both policies at the reference and samples actions independently given the context. It then fits any maximum-likelihood model in P and deploys its equilibrium policy as the first player. The second player continues to sample from the reference. The game payoff is the win probability minus the first player's KL to the reference plus the second player's KL, weighted by 1/η. Regret sums the gap between the true game value and the true payoff against a minimizing best response.

$$
\mathrm{Reg}_{\rm GP}(T)\le f(\eta)\bigl(d_{\rm GP}(1,\mathcal P,T)+\log(1/\delta)\bigr)\log(NT/\delta)
$$

Can this rule satisfy the bound with probability at least 1−δ for η positive, T≥2 and any δ in (0,1), with log f(η) = o(η)? Require one f for all realizable instances, reference policies and likelihood-maximizing fits. The finite full-support setting and squared-width dimension d_GP with λ=1 specify the general-preference branch of the authors’ question.

## What the evidence establishes

- **Wu et al. · Dec 2025** · [Theorem 1, with explicit factors on p. 30, p. 6](<https://papers.neurips.cc/paper_files/paper/2025/file/9b8b97be7dc3364562a576701599822f-Paper-Conference.pdf#page=6>) — The original greedy method gives a logarithmic-in-rounds bound times the preference class dimension, with an exponential factor in the inverse penalty weight.
- **Wang et al. · 20 Sept 2026** · [Theorem 2, with Algorithm 2 on p. 10, p. 11](<https://arxiv.org/pdf/2609.13564v2#page=11>) — With equilibrium initialization and the same later updates, the dimension-dependent prefactor is order η exp(η). A second bound removes the dimension and adds a logarithm in the number of rounds and a larger exponential factor.
- **Wang et al. · 20 Sept 2026** · [Corollary 2, p. 11](<https://arxiv.org/pdf/2609.13564v2#page=11>) — An informative choice of the second action gives a bound linear in η up to logarithms and class complexity.
- **Nan et al. · 23 Oct 2026** · [Proposition 3.2, p. 6](<https://arxiv.org/pdf/2606.01382v3#page=6>) — A lower bound exhibits an exponential comparison cost for a different iterative policy update based on mirror descent.

Choosing the second action for information changes the fixed-reference sampling rule.

## Source

Di Wu, Chengshuai Shi, Jing Yang, Cong Shen · [Greedy Sampling Is Provably Efficient for RLHF](<https://papers.neurips.cc/paper_files/paper/2025/file/9b8b97be7dc3364562a576701599822f-Paper-Conference.pdf#page=21>) · NeurIPS 2025 · Appendix A.2, first listed direction, p. 21.

[Original formulation · October 2025 preprint, p. 14](<https://arxiv.org/pdf/2510.24700v1#page=14>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-070) · [All questions](../../../README.md)
