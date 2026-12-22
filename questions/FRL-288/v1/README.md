# Can a linear MDP learner avoid a horizon penalty in polynomial time?

FRL-288 · Revision 1 · Open question · Posed 17 Nov 2026 · [FrontierRL](https://frontierrltheory.com/questions/frl-288.html)

Learning theory › Linear MDPs · Online episodic · Cumulative regret

Shared dynamics across the stages of an episode can yield regret guarantees with only logarithmic dependence on episode length. The known guarantee for general linear MDPs uses a computationally costly elimination procedure.

## Formulation

Consider an online finite MDP with S states, A actions, H steps per episode and known feature vectors φ(s,a) in the d-dimensional Euclidean unit ball. The same unknown transition kernel P(·|s,a)=Mφ(s,a) is used at all stages, with ‖Mᵀv‖₂≤√d for every ‖v‖∞≤1. The learner knows a time-independent deterministic nonnegative reward r(s,a)=⟨θ,φ(s,a)⟩ with ‖θ‖₂≤√d. Total reward from any starting state under every policy is at most one almost surely. At each episode k, an initial state s₁ᵏ is selected possibly using previous history and revealed to the learner. The learner chooses a policy using its observations and sees the successive states, actions and rewards, with no generative simulator. Regret R_K sums the differences between optimal and played-policy values from the K initial states.

$$
R_K\le \widetilde O(d^{c_1}\sqrt K+d^{c_2}),\qquad c_1,c_2\text{ universal constants}
$$

Does a learner attain this bound with probability at least 1−δ, uniformly over the stated models, revealed starting-state sequences, K, and δ in (0,1)? Logarithmic factors may involve d, H, K and 1/δ. The regret bound is independent of S and A. The source asks for a computationally efficient horizon-free guarantee. As explicit conventions, specialize to known deterministic time-independent rewards and require polynomial arithmetic time in S, A, d, H, K and log(1/δ) for finite explicitly given features.

## What the evidence establishes

- **Zhang et al. · May 2024** · [Theorem 1, p. 2](<https://proceedings.iclr.cc/paper_files/paper/2024/file/ee1e549d6fb7c58ed06557bfc264335c-Paper-Conference.pdf#page=2>) — For the homogeneous linear MDP, including unknown stochastic rewards with linear mean and bounded return, proves high-probability regret Õ(d⁵·⁵√K+d⁶·⁵) using computationally inefficient elimination.
- **Zhao et al. · Jul 2023** · [Theorem 3.3, p. 12](<https://proceedings.mlr.press/v195/zhao23a/zhao23a.pdf#page=12>) — Provides computationally efficient variance-adaptive regret Õ(d√Var*+d²), where Var* sums episode variance bounds, yielding worst-case Õ(d√K+d²) via Corollary 3.4. This assumes a linear-mixture transition model.
- **Zhao et al. · 17 Nov 2026** · [Theorem 5.1 and Remark 5.2, p. 11](<https://arxiv.org/pdf/2611.23596v1#page=11>) — An efficient variance-aware algorithm for time-inhomogeneous linear MDPs achieves worst-case regret Õ(d√(H³K)+d⁵H⁴) when per-step rewards are bounded by one.

The linear-mixture model exposes transition features indexed by the successor state and uses a single shared unknown parameter. In a linear MDP the transition measures themselves are unknown.

## Source

Qingyue Zhao, Qiwei Di, Jiafan He, Heyang Zhao, Kaixuan Ji, Quanquan Gu · [Efficient Variance-Aware Reinforcement Learning in Time-Inhomogeneous Linear MDPs](<https://arxiv.org/pdf/2611.23596v1#page=33>) · arXiv 2611.23596v1 · Appendix D, last paragraph, p. 33.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-288) · [All questions](../../../README.md)
