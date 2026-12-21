# What determines regret with hidden rewards and a continuum of actions?

FRL-167 · Revision 1 · Open question · Posed 7 Feb 2023 · [FrontierRL](https://frontierrltheory.com/questions/frl-167.html)

Learning theory › Stochastic partial monitoring · Compact action set · Minimax regret growth

In partial monitoring, each action reveals a signal that can differ from its reward. Finite action sets have a complete classification by how informative their signals are. A continuum of actions can make the shape of the action set matter as well.

## Formulation

Fix a compact action set A and a bounded convex parameter set Θ in ℝᵈ. For each action a, the learner knows a bounded reward vector φₐ and a bounded linear map Mₐ into ℝᵐ. One unknown θ∈Θ stays fixed. At round t the learner chooses aₜ from the observed history and receives Mₐₜθ plus centered noise, with a known uniform conditional sub-Gaussian bound. The reward φₐₜᵀθ is hidden. Compare against the best single action for θ and assume the optimum exists. For each fixed game, take expected minimax regret over all feasible θ and all allowed feedback laws, with unrestricted randomized policies.

$$
\mathfrak R_n^*=\inf_\pi\sup_{\theta,\,\mathrm{noise}}\mathbb E\sum_{t=1}^n\big(\sup_{a\in A}\phi_a^\top\theta-\phi_{a_t}^\top\theta\big).
$$

Can the growth of minimax regret in n be classified from the geometry of the reward vectors and how actions reveal the parameter? Taking worst-case feedback within the uniform noise bound specifies the minimax convention.

## What the evidence establishes

- **Kirschner et al. · Aug 2023** · [Theorem 9, p. 19](<https://www.jmlr.org/papers/volume24/22-1248/22-1248.pdf#page=19>) — For finite actions, the relevant signal spans classify the rates as zero, square-root, two-thirds power, or linear up to logarithms.
- **Kirschner et al. · Jul 2020** · [Theorem 8, p. 8](<https://proceedings.mlr.press/v125/kirschner20a/kirschner20a.pdf#page=8>) — Information-directed sampling attains square-root regret up to logarithms for globally observable games with a smooth full-dimensional convex action set of uniformly positive curvature.
- **Lattimore · Jul 2022** · [Theorem 3, p. 5](<https://proceedings.mlr.press/v178/lattimore22a/lattimore22a.pdf#page=5>) — A generalized information ratio characterizes the asymptotic regret exponent for finitely many actions and possibly infinitely many outcomes in an adversarial model.
- **Gennaro et al. · 14 Jan 2026** · [Conclusion, p. 11](<https://arxiv.org/pdf/2510.19158v2#page=11>) — The adversarial linear partial-monitoring analysis covers finite action sets and identifies the lack of a general compact-action classification in the stochastic setting.

The unknown parameter is fixed throughout play and the learner receives only the signals attached to its chosen actions.

## Source

Johannes Kirschner, Tor Lattimore, Andreas Krause · [Linear Partial Monitoring for Sequential Decision Making: Algorithms, Regret Bounds and Applications](<https://www.jmlr.org/papers/volume24/22-1248/22-1248.pdf#page=19>) · JMLR 2023 · Section 4.3, final paragraph after Theorem 9, p. 19.

[First full classification question in the bounded convex parameter model · February 2023 preprint, p. 19](<https://arxiv.org/pdf/2302.03683v1#page=19>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-167) · [All questions](../../../README.md)
