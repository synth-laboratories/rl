# Can efficient planning match the regret of rarely switched deterministic policies?

FRL-574 · Revision 1 · Open question · Adapted from the formulation of 4 Jun 2022 · [FrontierRL](https://frontierrltheory.com/questions/frl-574.html)

Learning theory › Low switching cost · Tabular control with known rewards · Regret and policy changes

A tabular learner can keep regret on the square-root scale with few changes to its deployed policy by enumerating all remaining deterministic policies. Can it keep both guarantees with polynomial-time planning?

## Formulation

Run K≥2 episodes of length H≥2 in a tabular MDP from the same fixed initial state. There are S≥2 states and A≥2 actions. The transition tables Pₕ are unknown, fixed across episodes, and may differ by stage. The deterministic stage-dependent reward table rₕ(s,a)∈[0,1] is known. Let T=KH. Before play the learner chooses a deterministic set U of allowable policy-change boundaries using only K, H, S, A, the start, the reward table and the confidence parameter δ. For each episode k, it deploys a deterministic Markov policy πₖ whose action depends only on the current state and stage. Past trajectories and learner randomness may be used to choose policies at those boundaries, and the learner observes its full trajectories. Let V^π be the expected episode reward from the fixed start. The regret R_K is the sum of V★−V^{πₖ} for the policies deployed. A switch is one change of the full deployed policy between consecutive episodes, with the initial deployment free.

$$
N_{\mathrm{switch}}\le |U|\le O\!\left(HSA(1+\log\log T)\right),\qquad R_K\le\widetilde O\!\left(\sqrt{H^5S^2AK}+S^3A^2H^5K^{1/4}\right).
$$

Is there a single algorithm that obeys the first bound on every run and satisfies the second with probability at least 1−δ for each admissible MDP and δ in (0,1)? The tilde hides only logarithms in K, H, S, A and 1/δ. Count all arithmetic operations and comparisons at unit cost. Require total work polynomial in K, H, S, A and log(1/δ), including planning, estimation and any oracle implementation.

## What the evidence establishes

- **Qiao et al. · Jul 2022** · [Theorem 4.1 and the computational efficiency paragraph on p. 7, p. 6](<https://proceedings.mlr.press/v162/qiao22a/qiao22a.pdf#page=6>) — The APEVE regret analysis gives the displayed two terms with few scheduled policy changes. The algorithm enumerates surviving deterministic policies. The related lower-bound construction in Appendix H uses unknown rewards.
- **Zhang et al. · Nov 2022** · [Theorem 1, p. 2, and Section 4, p. 6, p. 2](<https://proceedings.neurips.cc/paper_files/paper/2022/file/9bcd1fa0c05e5f25ba7a1261f1852e82-Paper-Conference.pdf#page=2>) — A polynomial-time algorithm attains a leading square-root term with order H + log log K fixed batches. Its bound also has a K^(3/8) term. One deployed mixture can draw a new exploration policy each episode.
- **Zhang et al. · 10 Mar 2026** · [Theorems 4.1–4.2, pp. 8–9, p. 8](<https://arxiv.org/pdf/2506.04626v2#page=8>) — Model-free Q-learning can attain minimax-order leading regret with a logarithmic switching guarantee. Its switch bound is of order H³SA log(T/(HSA)) in the stated large-horizon regime.
- **Hu et al. · 23 Nov 2026** · [Algorithm 4.1, p. 8, and Section 4.2, pp. 9–10, p. 8](<https://arxiv.org/pdf/2605.00393v2#page=8>) — Planning can use small-support mixtures in a fixed schedule. The algorithm samples a component independently in each episode. A bound on support size alone leaves the number of changes between episodes uncontrolled.

The authors ask for computational efficiency. This version keeps both terms of their theorem and prescribes all eligible boundaries in advance, for all problem sizes. Each interval uses a single deterministic table. Even a one-entry change or a change of component within a fixed mixture counts.

## Source

Dan Qiao, Ming Yin, Ming Min, Yu-Xiang Wang · [Sample-Efficient Reinforcement Learning with loglog(T) Switching Cost](<https://proceedings.mlr.press/v162/qiao22a/qiao22a.pdf#page=7>) · ICML 2022 · Section 4, Computational efficiency, p. 7, and Theorem 4.1, p. 6, p. 7.

[First located explicit formulation · arXiv v2, Section 4, PDF p. 12](<https://arxiv.org/pdf/2202.06385v2#page=12>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-574) · [All questions](../../../README.md)
