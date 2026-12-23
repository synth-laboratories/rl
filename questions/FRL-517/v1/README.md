# Can delayed reports preserve the optimal horizon dependence?

FRL-517 · Revision 1 · Open question · Adapted from the formulation of 13 May 2023 · [FrontierRL](https://frontierrltheory.com/questions/frl-517.html)

Learning theory › Delayed bandit feedback · Tabular adversarial MDP with unknown dynamics · High-probability regret

A learner sees the trajectory it is generating, but the losses on that trajectory may arrive several episodes later. Can it keep the optimal horizon dependence in regret when the transition law is also unknown?

## Formulation

An agent runs K episodes of a tabular MDP with H steps, S nonterminal states across disjoint layers, A actions and a fixed initial state. The transition kernel is fixed and unknown. An oblivious adversary chooses a loss table ℓₖ with values in [0,1] and an integer delay dₖ≥0 for each episode before play. Using only past observations and its randomness, the learner chooses a randomized Markov policy πₖ for episode k. It sees its visited states and actions as they occur. The H losses incurred on that trajectory are delivered together with the originating episode index at the end of episode k+dₖ, if that episode occurs during the run. The learner is given K, the total delay D=∑ₖdₖ and the failure probability δ. It has ordinary episode access and unrestricted computation.

$$
R_K\le\widetilde O\left(H\sqrt{SAK}+H\sqrt D+q(H,S,A,\log(1/\delta))\right)
$$

Can one algorithm and a fixed polynomial q guarantee the displayed bound with probability at least 1−δ over trajectories and learner randomization for every instance, sequence and δ in (0,1)? R_K is the sum of the chosen policies’ expected episode losses minus the minimum cumulative expected loss over a single fixed Markov policy evaluated in the true MDP. The bound hides only logarithmic factors, and q is independent of the episode count and all delays. The joint target, confidence requirement, additive polynomial and allowance for any algorithm specialize the authors’ horizon question to the loss-only delay protocol.

## What the evidence establishes

- **Lancewicki et al. · Jul 2023** · [Appendix C, Theorem C.1, p. 26](<https://proceedings.mlr.press/v202/lancewicki23a/lancewicki23a.pdf#page=26>) — Delay-adapted policy optimization gives square-root dependence on episode count and total delay at high probability for unknown transitions. Its leading terms have larger horizon and state factors, and its bound also includes the maximum delay.
- **Zierahn et al. · Mar 2025** · [Section 7, Theorem 14, p. 23](<https://www.jmlr.org/papers/volume26/24-0496/24-0496.pdf#page=23>) — The unknown-transition bound attains a delay term of order H times the square root of total delay up to logs in expectation. It also has larger state and horizon factors in the episode term and a separate term linear in the maximum delay.
- **Kulkarni et al. · 15 Dec 2026** · [Section 6, Theorem 6.1, and Section 7 (p. 21), p. 20](<https://arxiv.org/pdf/2611.17214v2#page=20>) — With loss-only delays, the high-probability bound depends on total delay without a separate maximum-delay penalty. Both leading terms carry one more factor of H than the displayed target.
- **Li & Tsuchiya · 26 Nov 2026** · [Section 5, Theorem 5.1, p. 9](<https://arxiv.org/pdf/2611.36511v1#page=9>) — For immediate loss observations, an occupancy-measure method matches the episode term at high probability. Its algorithm can defer internal updates after observing losses, while this question allows an adversary to defer the observations themselves.

Feedback identifies its originating episode and includes the individual observed losses. States are observed immediately, and an episode’s loss report can arrive after training ends.

## Source

Tal Lancewicki, Aviv Rosenberg, Dmitry Sotnikov · [Delay-Adapted Policy Optimization and Improved Regret for Adversarial MDP with Delayed Bandit Feedback](<https://proceedings.mlr.press/v202/lancewicki23a/lancewicki23a.pdf#page=9>) · ICML 2023 · Section 6, first open question, with the quantitative gap restated by Kulkarni et al. in Section 7, p. 9.

[Original formulation · May 2023 preprint, p. 9](<https://arxiv.org/pdf/2305.07911v1#page=9>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-517) · [All questions](../../../README.md)
