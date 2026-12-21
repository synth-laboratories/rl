# Can offline policy learning keep its variance advantage without a horizon cost?

FRL-227 · Revision 1 · Conjecture · Posed 29 Oct 2024 · [FrontierRL](https://frontierrltheory.com/questions/frl-227.html)

Learning theory › Offline model fitting · Logged episodes · Return variance and gap

Offline learning can be faster when a comparator policy's return is predictable. Can it keep that advantage as episodes grow longer without paying even a logarithmic cost in their length?

## Formulation

Consider an H-step tabular MDP with S states, A actions, a fixed known start and known deterministic rewards. Total return lies in [0,1]. The unknown time-homogeneous kernel belongs to the candidate class, and every candidate policy value lies in [0,1] at every state and stage. The K logged episodes may adapt actions to all preceding observations. For a deterministic stage-dependent Markov comparator π, let σ²π be its return variance. With probability at least 1−δ/2, for every stage and candidate kernel the mean squared Hellinger distance from the true kernel under comparator occupancy is at most Cπ times the logged mean for that stage.

$$
V^\pi-V^{\widehat\pi}\le \widetilde O\!\left(S\sqrt{A C^\pi\sigma_\pi^2/K}+S^2 A C^\pi/K\right)
$$

For each comparator with this coverage guarantee, can one offline learner achieve the policy gap with probability at least 1−δ? Suppressed logarithms may involve S, A, K and 1/δ. The target retains the faster 1/K term when the comparator return is deterministic.

## What the evidence establishes

- **Wang et al. · Apr 2025** · [Corollary 5 and Example 3, p. 10](<https://proceedings.iclr.cc/paper_files/paper/2025/file/e440711b13548431aaa7b603a07fff55-Paper-Conference.pdf#page=10>) — Pessimistic likelihood planning proves these two terms with a log(KHS/δ) factor under the square root and in the 1/K term.
- **Yin & Wang · Dec 2021** · [Proposition 4.6 and Theorem 4.1 on p. 6, p. 7](<https://papers.nips.cc/paper_files/paper/2021/file/212ab20dbdf4191cbcdcf015511783f4-Paper.pdf#page=7>) — Pessimistic value iteration adapts to conditional continuation-value variances in a stage-varying model. Even with bounded total return, the worst-case rate there retains a polynomial horizon factor.
- **Zhou et al. · 22 Jul 2026** · [Theorem 3, p. 15](<https://arxiv.org/pdf/2607.19854v1#page=15>) — Online exploration achieves regret of order √(SAK) + S⁸A³ up to logs independent of the horizon. It relies on collecting fresh trajectories and controls cumulative regret.
- **Xi & Xie · 14 Dec 2026** · [Theorem 2 and episodic comparison on p. 24, p. 5](<https://arxiv.org/pdf/2612.22753v1#page=5>) — Discounted planning from independent logged transitions can require a number of samples quadratic in the effective horizon. The lower bound counts single transitions and uses a different coverage and reward regime.

A finite supplied list of candidate kernels already admits a bound that depends on the list size and omits the horizon.

## Source

Zhiyong Wang, Dongruo Zhou, John C. S. Lui, Wen Sun · [Model-based RL as a Minimalist Approach to Horizon-Free and Second-Order Bounds](<https://proceedings.iclr.cc/paper_files/paper/2025/file/e440711b13548431aaa7b603a07fff55-Paper-Conference.pdf#page=10>) · ICLR 2025 · Example 3 and Section 6, p. 10.

[Original adaptive-logging formulation · October 2024 preprint, p. 11](<https://arxiv.org/pdf/2408.08994v3#page=11>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-227) · [All questions](../../../README.md)
