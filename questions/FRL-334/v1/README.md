# Can exploring the most uncertain trajectory match deliberate coverage?

FRL-334 · Revision 1 · Open question · Posed 24 Oct 2022 · [FrontierRL](https://frontierrltheory.com/questions/frl-334.html)

Exploration › Pure exploration · Known deterministic episodic MDP · Instance-dependent PAC episodes

When the transition graph is known, an agent can explore the trajectory with the widest return-confidence interval. Deliberately covering under-sampled edges has a stronger statistical guarantee in general deterministic environments, while greedy uncertainty sampling has performed well in experiments.

## Formulation

Consider a finite episodic MDP with S states, A possible actions, horizon H, a fixed start, known deterministic stage-dependent transitions and legal actions, and independent Gaussian rewards with unknown means and known unit variance. Observe each reward when its state-action-stage edge is traversed. Use EPRL (Algorithm 1) with confidence intervals (5), action elimination, stopping and optimistic recommendation. A policy is active if it uses an active action at each state and stage with at least one active action. An empty active-action set there permits arbitrary legal actions. In every episode use the policy maximizing the sum of its trajectory’s confidence bonuses as in line 18. Give each unvisited edge reward estimate zero and infinite confidence radius, use a fixed ordering of policies to break ties and take the maximum over an empty policy set to be minus infinity. Let τ be the episodes until stopping.

$$
\tau\le \widetilde O(\phi^*(g)),\quad g_e=1+H^2/\max\{\bar\Delta_e,\bar\Delta_{\min},\varepsilon\}^2
$$

For each reachable edge e, let Δ̄_e be the optimal expected return minus the best expected return among policies traversing e. If there is a unique optimal trajectory and any positive edge gap, let Δ̄_min be the smallest positive edge gap. Otherwise set it to zero. Let φ*(g) be the minimum total nonnegative real flow leaving the start in the layered graph of reachable edges, conserved at every later decision vertex, with at least g_e units of flow on edge e. Is the sampler almost surely terminating, with the displayed bound and an ε-optimal recommendation from the start on one event of probability at least 1−δ, for all instances and ε and δ in (0,1/2)? The bound hides universal constants and logarithms of S, A, H, 1/ε and 1/δ. Theorem 3’s flow benchmark and the initialization and tie conventions specify one reading of the authors’ near-instance-optimality question.

## What the evidence establishes

- **Tirinzoni et al. · 24 Oct 2022** · [Theorems 2–3, Remark 4, and Theorem 13 (pp. 37–39), p. 7](<https://arxiv.org/pdf/2203.09251v3#page=7>) — Alternating maximum coverage and maximum diameter achieves the minimum-flow bound. Theorem 13 gives a worst-case stopping bound and a sum of inverse-gap requirements over edges for maximum-diameter-only sampling.
- **Tirinzoni et al. · 24 Oct 2022** · [Appendix E.2, Theorem 15, p. 43](<https://arxiv.org/pdf/2203.09251v3#page=43>) — For tree-shaped MDPs, where every reachable state beyond the start has a unique incoming edge, pure maximum-diameter sampling enjoys a sharper maximum-over-stage bound, with the same gap requirements.
- **Tirinzoni et al. · Feb 2023** · [Deterministic MDPs, comparison to EPRL, p. 8](<https://proceedings.mlr.press/v201/tirinzoni23a/tirinzoni23a.pdf#page=8>) — With known deterministic dynamics and bounded rewards, the optimistic BPI-UCRL variant attains a sum of inverse squared return gaps, floored at ε. It also lacks the unique-optimum minimum-gap refinement and the flow dependence of EPRL’s coverage bound.

The deterministic transition graph is known and the original maximum-diameter sampling and elimination rules are fixed.

## Source

Andrea Tirinzoni, Aymen Al-Marjani, Emilie Kaufmann · [Near Instance-Optimal PAC Reinforcement Learning for Deterministic MDPs](<https://arxiv.org/pdf/2203.09251v3#page=10>) · arXiv 2203.09251v3 · Section 7, Max-coverage vs max-diameter, p. 10.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-334) · [All questions](../../../README.md)
