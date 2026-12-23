# Can greedy Bradley–Terry learning avoid an exponential regret factor?

FRL-534 · Revision 1 · Open question · Adapted from the formulation of 28 Oct 2025 · [FrontierRL](https://frontierrltheory.com/questions/frl-534.html)

Learning theory › Preference-based reinforcement learning · Online contextual Bradley–Terry feedback · Regularized cumulative regret with high probability

Under Bradley–Terry feedback a greedy learner can fit a reward model and sample comparisons against a fixed reference. Its logarithmic-in-rounds regret bound grows exponentially as the KL penalty weakens.

## Formulation

Contexts are drawn independently from a fixed law. The action set is finite and the known reference policy has full support at every context. A supplied finite reward class R of size N contains the true reward r⋆ and all rewards take values in [0,1]. A comparison at context x between actions a and b has Bernoulli win probability σ(r⋆(x,a)−r⋆(x,b)), where σ is the logistic function. In round 1 both actions are sampled independently from the reference. Thereafter the learner fits any maximum-likelihood reward in R from past comparisons and samples the first action from the Gibbs policy given by exponentially tilting the reference with η times the fitted reward. It continues to sample the second action independently from the reference. The true value of a policy is its mean latent reward minus 1/η times its mean KL divergence to the reference. Regret sums the differences in this true value between the Gibbs policy for r⋆ and each deployed first policy. For each sequence of T comparison triples (xᵢ,aᵢ,bᵢ) and r,r′ in R, put h=r−r′ and gᵢ=h(xᵢ,aᵢ)−h(xᵢ,bᵢ). At round t take wₜ to be the supremum over r,r′ of |gₜ| divided by √(1+Σ gᵢ²), where the sum ranges over i strictly before t. The dimension d is the supremum over sequences of the sum of min(1,wₜ²) over all rounds.

$$
\mathrm{Reg}_{\rm BT}(T)\le f(\eta)\bigl(d+\log(1/\delta)\bigr)\log(NT/\delta),\quad \log f(\eta)=o(\eta)
$$

Does a single positive function f on the positive reals with the stated growth as η tends to infinity give this bound with probability at least 1−δ for every positive η, T ≥ 2, δ in (0,1), realizable instance and full-support reference? Require that probability for each measurable history-based rule for selecting a maximizing fit. The event may depend on the rule.

## What the evidence establishes

- **Wu et al. · Dec 2025** · [Definition 4 and Theorem 2, with explicit dependence in Appendix D.2, p. 31, p. 6](<https://papers.neurips.cc/paper_files/paper/2025/file/9b8b97be7dc3364562a576701599822f-Paper-Conference.pdf#page=6>) — The greedy fixed-reference procedure has logarithmic regret times a comparison dimension. The explicit dependence on the inverse penalty is of order η exp(2η).
- **Wang et al. · 20 Sept 2026** · [Theorem 3 and Algorithm 2 on p. 10, p. 12](<https://arxiv.org/pdf/2609.13564v2#page=12>) — A second bound replaces dimension dependence with another logarithm in the number of rounds while keeping η exp(2η). The presented initialization uses a chosen reward fit in the first round.
- **Wang et al. · 20 Sept 2026** · [Corollary 3 and Appendix D.2.3, Eq. (36), p. 34, p. 12](<https://arxiv.org/pdf/2609.13564v2#page=12>) — BT-UCB gets a bound at most linear in η up to logarithms and class complexity by choosing the second action using comparison uncertainty.
- **Lee et al. · 16 Jun 2026** · [Theorem 4.2 and Assumption 4.1 on p. 7, p. 8](<https://arxiv.org/pdf/2602.23116v3#page=8>) — A related greedy algorithm for generalized bilinear preferences has a bound linear in η up to logs and problem parameters for regularized best-response regret. Its second-action policy must meet a quantitative feature-coverage condition.
- **Nan et al. · 23 Oct 2026** · [Proposition 3.2, with the hard instance on p. 28, p. 6](<https://arxiv.org/pdf/2606.01382v3#page=6>) — Iterative Nash preference optimization can require exponentially many comparisons for a general preference game. The update rule, preference model and equilibrium criterion differ from the latent-reward problem here.

This version tests the authors’ question for bounded latent rewards and a finite class under Bradley–Terry comparisons. The dimension evaluates each earlier pair at its own context as in Definition 3 of Wang, Hong and Wang. The reference can put arbitrarily little mass on a good action. The formulation for unrestricted preference games has a different objective.

## Source

Di Wu, Chengshuai Shi, Jing Yang, Cong Shen · [Greedy Sampling Is Provably Efficient for RLHF](<https://papers.neurips.cc/paper_files/paper/2025/file/9b8b97be7dc3364562a576701599822f-Paper-Conference.pdf#page=21>) · NeurIPS 2025 · Appendix A.2, first direction, with Theorem 2 on p. 6 and Remark 1 on p. 31, p. 21.

[Original formulation · October 2025 preprint, p. 14](<https://arxiv.org/pdf/2510.24700v1#page=14>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-534) · [All questions](../../../README.md)
