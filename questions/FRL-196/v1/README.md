# Can slower step-size decay make any gain work in average-reward Q-learning?

FRL-196 · Revision 1 · Conjecture · Posed 5 Apr 2026 · [FrontierRL](https://frontierrltheory.com/questions/frl-196.html)

Learning theory › Average-reward Q-learning · One fixed-policy trajectory · Mean squared span error

The best bound for harmonic visit-count steps in average-reward Q-learning needs a sufficiently large gain. Can a slower-decaying schedule make the rate exponent insensitive to that gain?

## Formulation

Use a finite average-reward MDP with deterministic rewards in [−1,1] and a one-step Bellman operator that contracts in span. Here span is half the difference between the largest and smallest coordinates. Fix the starting state and table. Sample one trajectory from a fixed full-support policy that makes the state chain irreducible and aperiodic. At step k add the gain times R(s,a) + max_b Q_k(S_{k+1},b) − Q_k(s,a) to the visited pair (s,a). Use gain a(k+h)^(1−z)/(N_k(s,a)+h) with a,h positive and z in (0,1). The visit count N_k includes the current pair. Let Q* be an optimal differential action-value table, defined up to a common additive constant. Take expectation over the trajectory.

$$
\mathbb E[\operatorname{span}(Q_k-Q^\star)^2]=O(k^{-z})\qquad(0<z<1)
$$

Chen and Nanda conjecture that the exponent z holds for every positive gain a. Squared span error follows the convention in their harmonic theorem and the result they cite for the power-law rate. The rate constant and transient can depend on a, h and the instance.

## What the evidence establishes

- **Chen & Nanda · 5 Apr 2026** · [Theorem 3.2, p. 7](<https://arxiv.org/pdf/2504.18743v2#page=7>) — For z=1, the same algorithm has a mean-square bound of order 1/k up to logarithms when a(1−χ) exceeds two, where χ is the one-step span contraction factor.
- **Chen & Nanda · 5 Apr 2026** · [Appendix C.2, Figure 6, p. 65](<https://arxiv.org/pdf/2504.18743v2#page=65>) — The simulation varies the decay exponent at a fixed gain and plots span error.
- **Chen et al. · 29 Jan 2026** · [Section 5, Theorems 5.1 and 5.2, p. 10](<https://arxiv.org/pdf/2601.21301v1#page=10>) — Explicit or implicit lazy Q-learning attains inverse-square accuracy dependence under a reachability condition. The result uses modified updates and its own prescribed harmonic local clock.
- **Saha et al. · 15 Dec 2026** · [Section 5, Choices of stepsizes, p. 11](<https://arxiv.org/pdf/2610.20347v2#page=11>) — The December revision discusses a slower polynomial-step rate for empirically corrected multi-step option targets. Its bias counterexample also concerns multi-step targets.

A method that changes the trajectory by adding lazy transitions or replaces the single-transition target with a multi-step estimate would change the learning rule.

## Source

Zaiwei Chen, Phalguni Nanda · [From Set Convergence to Pointwise Convergence: Finite-Time Guarantees for Average-Reward Q-Learning with Adaptive Stepsizes](<https://arxiv.org/pdf/2504.18743v2#page=13>) · arXiv 2504.18743v2 · Section 5.3, second stepsize schedule, p. 13.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-196) · [All questions](../../../README.md)
