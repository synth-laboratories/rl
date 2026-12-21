# Can low V-type Bellman eluder dimension give square-root regret?

FRL-108 · Revision 1 · Open question · Posed 7 Jun 2021 · [FrontierRL](https://frontierrltheory.com/questions/frl-108.html)

Exploration › Bellman complexity · Episodic online RL · Cumulative regret

Small V-type Bellman eluder dimension makes it possible to learn a good policy in polynomially many episodes. Can a learner also keep the cumulative cost of its exploratory actions at the square-root rate?

## Formulation

An unknown H-step MDP has A actions, a fixed starting state s₁ and deterministic nonnegative rewards that sum to at most one on every trajectory. The learner sees each state, takes an action and observes its reward and next state. A known finite class F of stage-indexed action-value functions in [0,1] contains Q*. At stage h, a V-type residual is the difference between fₕ and its one-step Bellman backup of fₕ₊₁, evaluated at the action greedy for fₕ. Use fixed tie breaking. Let D_F,h contain the laws of the stage-h state under policies greedy for each g in F. Assume the distributional eluder dimension of these residual functions under D_F,h is at most d for every stage and every positive accuracy scale.

$$
\mathbb E\!\left[\sum_{k=1}^K(V_1^\star(s_1)-V_1^{\pi_k}(s_1))\right]\le\widetilde O(\operatorname{poly}(H,A,d,\log(2+|\mathcal F|))\sqrt K)
$$

The regret charges the policy π_k actually executed in episode k, including any exploratory actions. Can the bound hold for every episode budget K and every MDP in the stated class, independently of the number of states? This formulation uses the finite-class realizability setting of V-type OLIVE, a uniform dimension bound over scales and expected regret.

## What the evidence establishes

- **Jin et al. · Dec 2021** · [Theorem 23, V-type OLIVE, p. 5](<https://proceedings.neurips.cc/paper_files/paper/2021/file/6f5e4e86a87220e5d361ad82f1ebc335-Supplemental.pdf#page=5>) — V-type OLIVE finds a near-optimal policy using polynomially many episodes in the finite realizable setting. The guarantee concerns the policy it returns after exploration.
- **Dong et al. · 20 Jun 2020** · [Corollary 5.10 and Assumption 2.2 on p. 7, p. 16](<https://arxiv.org/pdf/1909.02506v3#page=16>) — Adaptive Value-function Elimination attains square-root cumulative regret using a low-rank Bellman factorization and a value class closed under concatenating stages.
- **Liu et al. · Apr 2026** · [Section 5.1, Table 1 and Appendix H.4, p. 9](<https://proceedings.iclr.cc/paper_files/paper/2026/file/0c4bc137edaf0eb7f66a87275a8be706-Paper-Conference.pdf#page=9>) — With bounded V-type dimension, the stochastic Dig-DEC framework bounds expected executed-policy regret by order K to the 7/9 power, improving the exponent to 2/3 with Bellman completeness.
- **Liu et al. · 8 Dec 2026** · [Lemma D.5, Eq. (D.4), and regret definition Eq. (2.4) on p. 8, p. 51](<https://arxiv.org/pdf/2305.18258v3#page=51>) — MEX bounds the regret of recommended greedy policies at the square-root rate. Its data collection uses separate rollouts that play a uniformly random action at the target stage.

Scoring recommended policies while collecting trajectories with a different policy gives a different regret benchmark.

## Source

Chi Jin, Qinghua Liu, Sobhan Miryoosefi · [Bellman Eluder Dimension: New Rich Classes of RL Problems, and Sample-Efficient Algorithms](<https://proceedings.neurips.cc/paper_files/paper/2021/file/6f5e4e86a87220e5d361ad82f1ebc335-Supplemental.pdf#page=5>) · NeurIPS 2021 supplement · Supplement Section B.1, final paragraph, following Definition 20 on p. 4, p. 5.

[Original formulation · 2021 preprint v3, p. 20](<https://arxiv.org/pdf/2102.00815v3#page=20>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-108) · [All questions](../../../README.md)
