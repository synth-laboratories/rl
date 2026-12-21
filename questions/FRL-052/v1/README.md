# Can offline learning achieve a cubic horizon cost with linear features?

FRL-052 · Revision 1 · Open question · Posed 8 Aug 2024 · [FrontierRL](https://frontierrltheory.com/questions/frl-052.html)

Learning theory › Offline reinforcement learning · Linear MDPs · Episodes for a policy

Suppose the recorded games cover every direction in a known feature space. For a fixed accuracy, is a sample size proportional to the cube of the episode length enough, even when the rules change from one stage to the next?

## Formulation

Observe N independent episodes of H steps from one behavior policy, with no further interaction. Use the linear model of Assumption 1. A known d-dimensional feature φ has norm at most one. At each stage, the unknown reward in [0,1] and transition probabilities are linear in φ, with signed transition measures allowed. Assume the smallest eigenvalue of the population second moment of φ under the behavior policy is at least c/d at each stage for a fixed positive c.

$$
V_1^*(\rho)-V_1^{\widehat\pi}(\rho)\le\widetilde O\!\left(\sqrt{\frac{d^2H^3}{N}}\right)
$$

Can an offline learner guarantee this leading error with probability at least one minus δ above an explicit polynomial sample threshold? Values are expected sums of rewards from initial law ρ. The bound may hide logarithms in d, H, N and 1/δ, with constants depending on c. It should be independent of the numbers of states and actions.

## What the evidence establishes

- **Xiong et al. · May 2023** · [Assumption 1, p. 3](<https://weixiongust.github.io/WeiXiongUST/offlinelinearrl.pdf#page=3>) — The coverage condition uses a population expectation at each stage. Here its lower bound is a constant times the reciprocal of the feature dimension.
- **Xiong et al. · May 2023** · [Theorem 2 and interpretation on pp. 7–8, p. 7](<https://weixiongust.github.io/WeiXiongUST/offlinelinearrl.pdf#page=7>) — A bound using variance-weighted feature matrices gives the sharper horizon dependence for tabular problems. Replacing every conditional variance by its maximum loses a factor of H in the episode count.
- **Kitamura et al. · Jul 2023** · [Theorem 5.3, continued on p. 7, p. 6](<https://proceedings.mlr.press/v202/kitamura23a/kitamura23a.pdf#page=6>) — A cubic dependence on the effective horizon is available for a discounted model with a simulator that samples from chosen state-action pairs. An offline learner cannot choose which state and action to sample.
- **Hu et al. · Dec 2023** · [Theorem 4.2, p. 6](<https://papers.nips.cc/paper_files/paper/2023/file/a1c8a68e52499c9396854e3f967e37c0-Paper-Conference.pdf#page=6>) — The displayed cubic dependence comes with a relative covariance factor for the policy being learned. The marginal lower bound alone allows that factor to grow with dimension.
- **Tan et al. · Dec 2024** · [Section 5, offline horizon question, p. 10](<https://proceedings.neurips.cc/paper_files/paper/2024/file/d9251dc20346dffe9b6db86dcc6f8cc9-Paper-Conference.pdf#page=10>) — The conference version repeats the question. The paper’s hybrid guarantees also permit online exploration.
- **Xi & Xie · 14 Dec 2026** · [Theorem 2 and model on pp. 3–4, p. 5](<https://arxiv.org/pdf/2612.22753v1#page=5>) — The lower bound uses a discounted process, independent transition samples and a class of functions closed under Bellman updates. It does not impose this episodic linear model and coverage condition.

The coverage condition is on the normalized population matrix, before summing over episodes or adding a ridge. No constant bound on the ratio of optimal to behavior visitation probabilities is assumed. Counting individual transitions instead of episodes introduces another factor of H.

## Source

Kevin Tan, Wei Fan, Yuting Wei · [Hybrid Reinforcement Learning Breaks Sample Size Barriers in Linear MDPs](<https://arxiv.org/pdf/2408.04526v1#page=14>) · arXiv 2408.04526v1 · Section 5, offline horizon question, p. 14.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-052) · [All questions](../../../README.md)
