# Can horizon-free regret avoid a polynomial cost in the early episodes?

FRL-141 · Revision 2 · Preprint claim · Posed 22 Jul 2026 · [FrontierRL](https://frontierrltheory.com/questions/frl-141.html)

Learning theory › Horizon-free regret · Stationary tabular MDPs · Cumulative regret

When every episode pays at most one, the strongest horizon-free bounds have a leading term much like a contextual bandit's. Can the learner keep that scaling from the first episode?

## Formulation

Consider a finite tabular MDP with S states, A actions, a known horizon H, unknown time-homogeneous transitions and a known time-homogeneous deterministic nonnegative reward table. The sum of rewards on every realizable H-step trajectory is at most one. The learner interacts online for K episodes, each starting with a fresh draw from a fixed initial law. It observes its initial state, then states and rewards during play, and may choose a new deterministic Markov policy each episode. R_K sums the differences between the optimal value and the learner's episode-policy value at each observed initial state. The benchmark policy can depend on the remaining time.

$$
R_K\le \widetilde O\!\left(\sqrt{SAK}\right)\quad\text{with probability at least }1-\delta
$$

Can one algorithm guarantee this uniformly for all positive integer S, A, H and K and all δ in (0,1)? The sizes and confidence can be supplied to the learner. The bound may hide a universal constant and logarithms of S, A, K and 1/δ. It charges regret from the first episode and allows no dependence on H.

## What the evidence establishes

- **Zhou et al. · 22 Jul 2026** · [Theorem 3 and Appendix D, p. 31, p. 15](<https://arxiv.org/pdf/2607.19854v1#page=15>) — The bound has a leading term √(SAK) times a logarithm and an additive S⁸A³ term times a squared logarithm. The proof assumes H≥K, S≥200, A≥8 and the algorithm’s phase count m an integer dividing H with (H/m)/(20S log S)≥22. It uses the trivial regret bound for sufficiently small K.
- **Zhang et al. · Jun 2022** · [Theorem 1, p. 2](<https://proceedings.mlr.press/v178/zhang22a/zhang22a.pdf#page=2>) — Stationary exploration policies support a polynomial-time learner with horizon-free regret of order √(S⁹A³K) up to logarithms.
- **Chen · 15 Dec 2026** · [Theorem 1.2, with the remaining question in Section 8, p. 20, p. 2](<https://arxiv.org/pdf/2612.21737v2#page=2>) — For a sequence of state counts and horizons, every A≥2 and all sufficiently large K, hard instances with fixed starts and a known deterministic reward rule incur at least a universal constant times √(SAK log m) for every learner, in expectation and with probability at least 0.9. The construction has H⁸≤S and log m grows on the order of a triple logarithm of S. The lower bound leaves the logarithmic rate in this question possible.
- **Zhang et al. · Aug 2021** · [Abstract and overview of Monotonic Value Propagation, p. 1](<https://proceedings.mlr.press/v134/zhang21b/zhang21b.pdf#page=1>) — Monotonic Value Propagation has leading term √(SAK) and additive term S²A, both multiplied by logarithmic factors that can depend on H.
- **Sun · 16 Dec 2026** · [Theorem 1, p. 2](<https://zenodo.org/records/25289152/files/horizon-free.pdf#page=2>) — Yes. Sun reports a bound of order √(SAK) up to logarithms from the first episode, with no horizon factor. The algorithm still plans over H steps.

Bounding each step's reward separately or allowing stage-dependent transitions gives a different horizon-scaling problem.

## Source

Runlong Zhou, Zihan Zhang, Maryam Fazel, Simon S. Du · [Asymptotically Optimal Regret for Reinforcement Learning without Horizon Dependence](<https://arxiv.org/pdf/2607.19854v1#page=11>) · arXiv 2607.19854v1 · Section 5, Discussion, p. 11.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-141) · [All questions](../../../README.md)
