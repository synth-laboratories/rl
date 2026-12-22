# Can efficient multitask RL retain the regret advantage of shared Bellman representations?

FRL-280 · Revision 1 · Open question · Posed 8 Feb 2021 · [FrontierRL](https://frontierrltheory.com/questions/frl-280.html)

Representation learning › Representation sharing · Parallel episodic MDPs · Regret and arithmetic work

Training several control tasks with a shared representation can reduce total exploration costs. The known algorithm realizes these savings by solving a coupled nonconvex optimization.

## Formulation

Take M≥5 unknown H-stage undiscounted MDPs with common states and finite actions, separate dynamics and rewards. Each of T≥5 rounds reveals the initial states and executes one stage-dependent policy per task. The learner observes states, actions and realized rewards and may pool completed episodes. A given common map φ(s,a)∈ℝᵈ has norm at most one and can be evaluated at observed states for every action. At stage h, Qₕ contains tuples of functions φᵀθₕⁱ whose coefficient matrix has rank at most k and columns of norm at most one, with 1≤k≤min(d,M). Every taskwise optimal Bellman backup of a tuple from Qₕ₊₁ lies jointly in Qₕ, starting with the zero terminal tuple. All policy action values lie in [0,1]. For every fixed tuple the centered Bellman-target noise is conditionally independent across tasks and bounded in magnitude by one.

$$
\operatorname{Reg}(T)\le\widetilde O\!\left(HM\sqrt{dkT}+Hd\sqrt{kMT}\right)
$$

For every δ in (0,1), can one algorithm guarantee the displayed cumulative pseudo-regret with probability at least 1−δ uniformly over these instances? Count arithmetic operations and feature evaluations polynomial jointly in M, H, d, k, T, the number of actions and log(1/δ), with no dependence on the total number of states and no global optimization or simulator oracle. Regret sums the expected return shortfall for each task and episode policy at its observed initial state. The unit-ball coefficient sets, finite actions and arithmetic-work convention specialize the authors’ zero-error benchmark.

## What the evidence establishes

- **Hu et al. · Jul 2021** · [Definition 1, Algorithm 2 and Theorem 4, p. 7](<https://proceedings.mlr.press/v139/hu21a/hu21a.pdf#page=7>) — The joint least-squares algorithm attains the displayed regret with zero inherent Bellman error via a globally optimistic optimization with low-rank constraints. Running single-task methods independently gives a larger regret bound in the low-rank regime.
- **Pacchiano et al. · 24 Jun 2022** · [Section 5 (pp. 11–12), Corollary 4.8, p. 11](<https://arxiv.org/pdf/2206.12441v1#page=11>) — For multitask MatrixRL with common low-dimensional transition features, the authors give a rank-sensitive regret guarantee and a convex implementation of the optimistic step, assuming finite states and actions and a bilinear least-squares optimization oracle.
- **Lu et al. · 1 Mar 2025** · [Theorem 2 and Algorithm 2 on p. 13, p. 14](<https://arxiv.org/pdf/2503.00345v1#page=14>) — A general shared representation class admits a statistical cumulative regret bound in terms of eluder dimension and representation covering number. The algorithm uses joint nonlinear value fitting and optimization over a confidence set.
- **Fan · 5 Dec 2026** · [Theorem 1.1, p. 2](<https://arxiv.org/pdf/2612.08768v1#page=2>) — A recent preprint gives a claimed polynomial-time PAC algorithm for single-task linear Bellman completeness with stochastic transitions, arbitrary finite action sets and a uniform coefficient-boundedness assumption. Its guarantee uses polynomial sample complexity for one output policy.

Knowing the shared subspace beforehand, or receiving a simulator or global optimization oracle, changes the information or computational access of the learner.

## Source

Jiachen Hu, Xiaoyu Chen, Chi Jin, Lihong Li, Liwei Wang · [Near-Optimal Representation Learning for Linear Bandits and Linear RL](<https://proceedings.mlr.press/v139/hu21a/hu21a.pdf#page=8>) · ICML 2021 · Section 6, first future investigation, with Section 5 and Theorem 4, p. 8.

[Original formulation · February 2021 preprint, PDF page 12](<https://arxiv.org/pdf/2102.04132v1#page=12>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-280) · [All questions](../../../README.md)
