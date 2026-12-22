# Can a contextual bandit exploit noise variance revealed after choosing?

FRL-328 · Revision 1 · Open question · Posed 16 Oct 2024 · [FrontierRL](https://frontierrltheory.com/questions/frl-328.html)

Learning theory › Variance adaptation · Realizable contextual bandits · Variance-dependent regret

The uncertainty in measured rewards may vary abruptly. Can a learner obtain the sharp variance-dependent regret bound when a bound on its noise level is disclosed after its decision?

## Formulation

Let F be a known finite class of mean reward functions X × [A] → [0,1], with true f∗∈F. In T rounds the environment supplies context x_t, the learner chooses a_t and receives r_t = f∗(x_t,a_t) + ε_t in [0,1]. The fresh reward noise is conditionally centered with conditional variance at most σ_t², where σ_t∈[0,1]. A weak adversary determines σ_t from history through t−1, before the current action. The noise-scale bound σ_t is disclosed only at the end of round t. Put Λ = Σ_t σ_t² and R_T = Σ_t(max_a f∗(x_t,a) − f∗(x_t,a_t)). Let d be the eluder dimension of F in Definition 2.1 at threshold 1/T², and focus on the stated regime A ≤ d ≤ √(AT).

$$
R_T=\widetilde O\big(\sqrt{A\Lambda\log(|\mathcal F|/\delta)}+d\log(|\mathcal F|/\delta)\big)
$$

Can a single learner attain the Corollary 4.1 regret bound for every such weak-adversary noise-scale sequence when σ_t becomes available only at the end of round t? Exact conditional variances are a special case of the upper-bound convention in Section 4.2. The high-probability form and logarithmic dependence follow the corollary. The probability of success is at least 1 minus δ.

## What the evidence establishes

- **Jia et al. · Dec 2024** · [Corollary 4.1, p. 8](<https://papers.neurips.cc/paper_files/paper/2024/file/9861a7c3972ed5d36dda3826d44bb246-Paper-Conference.pdf#page=8>) — The authors obtain this exact rate by observing the current noise-scale bound before selecting the action.
- **Jia et al. · Dec 2024** · [Theorem H.1, p. 43](<https://papers.neurips.cc/paper_files/paper/2024/file/9861a7c3972ed5d36dda3826d44bb246-Paper-Conference.pdf#page=43>) — Appendix H treats the binary noise-scale bound case. Its theorem bounds expected regret by a square-root term in one plus the total variance bound, plus an additive term scaling with A times the sum of eluder dimension and log class size.
- **Pacchiano · Apr 2025** · [Theorem 4.10, p. 10](<https://proceedings.iclr.cc/paper_files/paper/2025/file/8633f1ae18764bc47cc44dfec6c6e446-Paper-Conference.pdf#page=10>) — For unknown, time-varying noise variance, a learner obtains a high-probability leading term proportional to the eluder dimension at scale B/T times the square root of total variance, up to logarithmic factors. B is the reward bound in that paper.

Allowing the adversary to choose the variance after observing the learner's current action changes the minimax lower bound, as shown by Theorem 5.1 of the source paper.

## Source

Zeyu Jia, Jian Qian, Alexander Rakhlin, Chen-Yu Wei · [How Does Variance Shape the Regret in Contextual Bandits?](<https://papers.neurips.cc/paper_files/paper/2024/file/9861a7c3972ed5d36dda3826d44bb246-Paper-Conference.pdf#page=10>) · NeurIPS 2024 · Section 7, first question, referring to Corollary 4.1 and Section 3.1, p. 10.

[Original formulation · October 2024 preprint, p. 10](<https://arxiv.org/pdf/2410.12713v1#page=10>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-328) · [All questions](../../../README.md)
