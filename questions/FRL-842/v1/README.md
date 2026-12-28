# How hard is it to certify a reward model’s training distribution?

FRL-842 · Revision 1 · Open question · Adapted from the formulation of 4 Mar 2025 · [FrontierRL](https://frontierrltheory.com/questions/frl-842.html)

Optimization › Reward safety · Discounted control under a learned reward · Certificate size and decision time

For unregularized optimization, Fluri et al. characterize exactly which state-action data distributions make every sufficiently accurate reward proxy safe. Their construction can take exponential time. They ask whether a faster construction is possible, and whether one violated constraint can be found without constructing the full matrix.

## Formulation

Take a known finite discounted MDP with reachable states, rational transitions, initial law, discount in (0,1), and true state-action reward R. Write J_R(π) for the expected discounted return from the initial law under a stationary randomized policy, and assume its range over policies is positive. Fix a rational normalized regret threshold L in (0,1). For positive error tolerance ε, a state-action distribution D is safe if every real proxy r satisfying E_D|r−R| ≤ ε(max R−min R) has the following property. Every stationary maximizer π̂ of J_r has normalized true regret (max_π J_R(π)−J_R(π̂))/(max_π J_R(π)−min_π J_R(π)) strictly below L. Theorem 3.5 guarantees the displayed entrywise characterization with one nonnegative matrix M depending on the MDP and L.

$$
D\in\operatorname{safe}(R,\varepsilon,L)\quad\Longleftrightarrow\quad MD>\varepsilon\,(\max R-\min R)\,\mathbf 1
$$

Determine the worst-case size and time complexity of constructing an explicit rational matrix M of this form. Can one always produce a polynomial-size matrix in polynomial time, or must some instances have superpolynomially many rows? Distinguish the number of rows from the time to list an output of that size. Separately, with rational D and ε supplied, characterize the bit complexity of deciding safety and returning a valid violated row of the characterization when D is unsafe, without requiring the entire matrix.

## What the evidence establishes

- **Fluri et al. · 8 Jul 2025** · [Theorem 3.5, p. 6, and Theorem C.16 in Appendix C.3.1, p. 6](<https://arxiv.org/pdf/2406.15753v3#page=6>) — An exact finite matrix of nonnegative rows exists and is shared by all error tolerances and data distributions for a given MDP and regret threshold.
- **Fluri et al. · 8 Jul 2025** · [Appendix C.3.3, Algorithm 1, pp. 37–38, and Appendix C.3.5, p. 39, p. 38](<https://arxiv.org/pdf/2406.15753v3#page=38>) — The authors give an explicit exponential-time construction and identify possible redundancy. This establishes neither the minimum worst-case row count nor the complexity of finding a violation for one distribution.

The explicit matrix acts on the original state-action coordinates of D, uses no auxiliary variables, and must work for all D and positive ε for the given MDP and L. Redundant rows can be omitted and any exact representation of the displayed form is admissible. The binary rational input model formalizes the computational question. Ties in proxy optimality count, D may have zero coordinates, and violating a strict row inequality includes equality.

## Source

Lukas Fluri, Leon Lang, Alessandro Abate, Patrick Forré, David Krueger, Joar Skalse · [The Perils of Optimizing Learned Reward Functions: Low Training Error Does Not Guarantee Low Regret](<https://arxiv.org/pdf/2406.15753v3#page=39>) · ICML 2025 · arXiv 2406.15753v3, 8 July 2025 · Appendix C.3.5, second item, PDF and printed p. 39, after Algorithm 1 and Theorem 3.5.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-842) · [All questions](../../../README.md)
