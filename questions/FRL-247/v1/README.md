# Can a linear MDP learner keep square-root regret with very few feedback batches?

FRL-247 · Revision 1 · Open question · Posed 3 Oct 2022 · [FrontierRL](https://frontierrltheory.com/questions/frl-247.html)

Learning theory › Batched online learning · Episodic linear MDPs · Regret and feedback rounds

An online learner may have to run an entire batch of episodes before using the feedback to choose its next policies. How few times can it update while keeping regret on the square-root scale?

## Formulation

Consider K episodes of length H≥2 from one fixed initial state, with known T=KH. The learner knows φ(s,a)∈ℝᵈ with norm at most one and d≥4. The stage-h transition law and mean reward are φ(s,a)ᵀμₕ and φ(s,a)ᵀθₕ, with unknown signed measures μₕ and vector θₕ. The Euclidean norms of μₕ(S) and θₕ are at most √d. Observed rewards lie in [0,1]. The learner fixes the lengths of B batches before play. Using completed batches, it chooses a policy or policy mixture for the next batch and receives full trajectories after that batch. Policies can use the current state and stage. The guarantee is uniform over these models, including poorly explored feature directions.

$$
B=O\!\left(\frac{H}{\log_d T}+\log\log T\right),\qquad R(T)=\widetilde O\!\left(\operatorname{poly}(d,H)\sqrt T\right)
$$

Can a fixed schedule with potentially unequal batches match the order of the lower bound while keeping regret on the square-root scale? Regret sums the expected return shortfall of the policy deployed in each episode. The target requires probability at least one minus δ for every confidence parameter δ, allowing logarithmic confidence factors. The fixed schedule and high-probability formulation specify a version of the authors’ matching-upper-bound question.

## What the evidence establishes

- **Qiao & Wang · 22 Feb 2023** · [Theorem 7.3, p. 15](<https://arxiv.org/pdf/2210.00701v2#page=15>) — The authors state this batch lower bound for square-root-order regret. Their proof combines a bandit reduction and a deployment lower bound for identifying a near-optimal policy.
- **Wang et al. · Dec 2021** · [Theorem 4.1, p. 6](<https://proceedings.neurips.cc/paper_files/paper/2021/file/70a32110fff0f26d301e58ebbca9cb9f-Paper.pdf#page=6>) — For equal-sized batches, the regret bound has a square-root term and a term proportional to dHT/B up to logarithms. On the order of √(T/(dH)) batches suffice to control the latter term.
- **Zhang et al. · Nov 2022** · [Theorem 1, p. 2](<https://proceedings.neurips.cc/paper_files/paper/2022/file/9bcd1fa0c05e5f25ba7a1261f1852e82-Paper-Conference.pdf#page=2>) — In tabular MDPs with known rewards, a leading square-root regret term is possible with order H plus log log K batches. The guarantee also has lower-order terms and depends on the numbers of states and actions.
- **Hu et al. · 23 Nov 2026** · [Corollary 8.7, p. 19](<https://arxiv.org/pdf/2605.00393v2#page=19>) — With a normalized finite model class, a fixed schedule of order log log T epochs split into H policy segments yields a regret bound with exponent three quarters in T, up to logarithms and model factors.

The budget counts predetermined feedback opportunities for full trajectories from a common starting state.

## Source

Dan Qiao, Yu-Xiang Wang · [Near-Optimal Deployment Efficiency in Reward-Free Reinforcement Learning with Linear Function Approximation](<https://arxiv.org/pdf/2210.00701v2#page=15>) · ICLR 2023 · arXiv 2210.00701v2 · Section 7.3, Theorem 7.3 and Section 8, p. 15.

[Original formulation · arXiv v1, p. 15](<https://arxiv.org/pdf/2210.00701v1#page=15>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-247) · [All questions](../../../README.md)
