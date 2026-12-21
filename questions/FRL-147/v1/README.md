# Can offline policy learning adapt when every model class is incomplete?

FRL-147 · Revision 1 · Open question · Posed 3 Nov 2022 · [FrontierRL](https://frontierrltheory.com/questions/frl-147.html)

Learning theory › Offline model selection · Nested value classes · Final policy loss

A small value-function class can be easier to fit from a fixed log even when it cannot represent every Bellman backup. Can a learner match the best trade-off between approximation and estimation without knowing which class offers it?

## Formulation

Consider an unknown H-step MDP with initial law ρ, a common transition kernel and deterministic rewards in [0,1]. For every stage h the log contains n independent one-step transitions with rewards from state-action law μₕ, independently across stages. Let C bound the ratio of each policy’s stage-h occupancy to μₕ, uniformly over all Markov policies and stages. The learner gets M nested finite classes F₁ ⊆ ⋯ ⊆ Fₘ of functions into [0,H], each containing zero. For class k let Aₖ be the largest over stages and functions g∈Fₖ of the smallest squared L²(μₕ) error when fitting the optimal Bellman backup of g with a member of Fₖ. Use zero continuation at the final stage. Assume every Aₖ is positive and unknown.

$$
V^*-V^{\widehat\pi}\lesssim \min_k\left\{\sqrt{CH A_k}+\sqrt{CH^3\log(M^2H|\mathcal F_k|/\delta)/n}\right\}
$$

Can one offline learner achieve this inequality on every admissible instance with probability at least 1−δ for each positive δ at most 1/e? Values are expected total rewards from ρ. The authors ask for the class’s own approximation error in the oracle bound. The displayed horizon, coverage and confidence factors use Corollary 2 as the benchmark.

## What the evidence establishes

- **Lee et al. · Dec 2022** · [Corollaries 1 and 2, p. 9](<https://proceedings.neurips.cc/paper_files/paper/2022/file/b51693c2ba5b5ddf67429966576fb962-Paper-Conference.pdf#page=9>) — ModBE adapts to the smallest complete class when there is one. When every class is incomplete, its guarantee measures how well each candidate class approximates backups of functions from the largest class.
- **Lee et al. · Jul 2022** · [Theorem 2 and Theorem 4 on p. 8, p. 6](<https://proceedings.mlr.press/v162/lee22k/lee22k.pdf#page=6>) — For linear contextual bandits, a lower bound rules out simultaneous adaptation to approximation, statistical complexity and class-specific coverage. With worst-action coverage in the bound, Theorem 4 obtains a near-oracle approximation and complexity trade-off.
- **Liu et al. · Dec 2025** · [Theorem 2, p. 5](<https://proceedings.neurips.cc/paper_files/paper/2025/file/3d4dc72d715bd6415d356293079adf3d-Paper-Conference.pdf#page=5>) — LSTD-Tournament selects among supplied functions at the square-root statistical rate for evaluation of a fixed policy. Its guarantee assumes one supplied function equals the true target action-value function and uses a pairwise feature coverage condition.
- **van der Laan et al. · 12 Nov 2026** · [Theorem 5.1, p. 9](<https://arxiv.org/pdf/2610.35748v2#page=9>) — Under a pairwise Bellman stability condition, the unweighted tournament competes with the best supplied approximate value function for a fixed policy. Its bound charges the number of candidates.

Each stage has its own independent transition sample. Correlation between stages of the same logged trajectory changes the data model.

## Source

Jonathan N. Lee, George Tucker, Ofir Nachum, Bo Dai, Emma Brunskill · [Oracle Inequalities for Model Selection in Offline Reinforcement Learning](<https://proceedings.neurips.cc/paper_files/paper/2022/file/b51693c2ba5b5ddf67429966576fb962-Paper-Conference.pdf#page=10>) · NeurIPS 2022 · Section 6, question (3), with Definition 1 and Eq. (2) on p. 5, p. 10.

[Original formulation · 2022 preprint v1, §6, p. 11](<https://arxiv.org/pdf/2211.02016v1#page=11>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-147) · [All questions](../../../README.md)
