# Can discounted recursive entropic value learning avoid the extra horizon factor?

FRL-463 · Revision 1 · Open question · Posed 30 May 2025 · [FrontierRL](https://frontierrltheory.com/questions/frl-463.html)

Learning theory › Risk-sensitive RL · Discounted generative model · Sup-norm Q error

Discounted recursive risk-sensitive value learning can be exponentially costly in the effective horizon. Can its reported sample upper bound be improved by a further polynomial factor?

## Formulation

Consider finite stationary MDPs with S states, A actions, known deterministic rewards r in [0,1], discount γ in [1/2,1), and unknown transitions P. An independent generative-model query at any (s,a) returns a fresh next state. Fix the entropic risk parameter β=1. The optimal Q-function is the unique fixed point Q*(s,a)=r(s,a)−γ log E[exp(−max_b Q*(s′,b)) | s,a]. Set H=1/(1−γ). Let N*(S,A,γ,ε,δ) be the least worst-case query budget for an algorithm with P(||Qhat−Q*||∞≤ε)≥1−δ on every such MDP. Take ε in (0,1/100] and δ in (0,1/4). Count all transition queries, including adaptive ones.

$$
N^*(S,A,\gamma,\varepsilon,\delta)=\widetilde O\left(SA\varepsilon^{-2}e^{1/(1-\gamma)}\right)
$$

Can the value-learning upper rate shed both additional powers of H, attaining the scale of the reported lower bound up to logarithms? Fixing β=1, γ≥1/2 and small ε is an editorial restriction of the authors’ general matching-bounds question. The tilde hides only logarithms in S,A,H,1/ε,1/δ. One algorithm for the supplied parameters must work uniformly over all unknown transition kernels and known reward functions.

## What the evidence establishes

- **Mortensen & Talebi · 18 May 2026** · [Theorem 3; hard-instance dimensions in Appendix F.2, pp. 28–31, p. 10](<https://arxiv.org/pdf/2506.00286v3#page=10>) — Theorem 3 reports a high-probability value-learning lower bound proportional to SAγ²(exp(|β|/(1−γ))−3)/(ε²β²) times a log factor in confidence and problem size, for small ε and δ. Its hard family uses two additional absorbing states.
- **Bahrami et al. · 3 Oct 2026** · [Theorem 1 and its small-ε simplification on p. 6, p. 5](<https://arxiv.org/pdf/2610.06931v1#page=5>) — Theorem 1 reports a refined plug-in Q-value iteration bound with the same exponential order as the reported lower bound in the small-ε regime, together with an additional (1−γ)⁻² factor.
- **Essakine & Vernade · Jul 2026** · [Theorem 4 (p. 10 in the COLT paper), p. 10](<https://raw.githubusercontent.com/mlresearch/v336/main/assets/essakine26a/essakine26a.pdf#page=10>) — Finite-horizon entropic best-policy identification with episode trajectories attains the lower bound’s exponential dependence. The target is terminal-return entropic policy quality rather than discounted recursive all-state Q error.
- **Bahrami et al. · 25 Nov 2026** · [Remark 2, p. 10](<https://arxiv.org/pdf/2611.34840v1#page=10>) — A November 2026 follow-up on offline recursive ERM reports a better simulator lower-bound expression near zero risk parameter. At fixed β=1 its exponential scale is unchanged, and it supplies no matching simulator value-learning upper bound.

Applying entropic utility once to an entire discounted random return, or identifying a policy from online trajectories, changes the estimation problem.

## Source

Amirparsa Bahrami, Oliver Mortensen, Mohammad Sadegh Talebi · [Near-Optimal Sample Complexity for Recursive Entropic Risk Reinforcement Learning with a Generative Model](<https://arxiv.org/pdf/2610.06931v1#page=11>) · arXiv 2610.06931v1 · Section 7, closing the bound gap; Section 5.1, comparison with lower bounds (p. 7), p. 11.

[Original matching-bound direction · May 2025 preprint, p. 11](<https://arxiv.org/pdf/2506.00286v1#page=11>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-463) · [All questions](../../../README.md)
