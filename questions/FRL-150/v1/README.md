# Can policy iteration cycle when it regroups similar states?

FRL-150 · Revision 1 · Open question · Posed 6 Feb 2022 · [FrontierRL](https://frontierrltheory.com/questions/frl-150.html)

Representation learning › State aggregation · Adaptive policy iteration · Policy cycling

Policy iteration can save work by evaluating a group of similar states together. If it rebuilds those groups after each policy change, can it keep revisiting the same policies?

## Formulation

Use a known finite MDP with rewards in [0,1], discount γ ∈ (0,1) and a deterministic initial policy. At each round recompute the current policy’s bisimulation pseudometric from zero for n steps, adding the absolute policy reward difference to γ times the 1-Wasserstein distance between the next-state laws. To partition the states, repeatedly choose the unassigned center with the most radius-ε neighbors in the full state set and group it with its unassigned neighbors. Average the policy’s rewards and its transition masses into each group uniformly over each source group. Solve this reduced Markov reward process exactly and greedify at each original state using the lifted values. Hold n ≥ 1 and positive ε fixed and break center and action ties by fixed orders.

$$
\exists k_0\ge 0,\ \ell\ge 2:\quad (\forall k\ge k_0)\ \pi_{k+\ell}=\pi_k,\qquad \pi_{k_0+1}\ne\pi_{k_0}.
$$

Do some model, initial policy, radius and iteration count give a nonconstant policy cycle? Exact greedification, the unregularized 1-Wasserstein case, uniform within-group weights and fixed tie orders specify one reading of the authors’ oscillation question.

## What the evidence establishes

- **Kemertas & Jepson · 14 Nov 2022** · [Theorem 3.5, p. 6](<https://arxiv.org/pdf/2202.02881v3#page=6>) — The authors bound long-run value loss for their regrouping procedure and give a sharper bound conditional on policy convergence.
- **Young & Sutton · 28 Oct 2020** · [Section 4, Figure 1(a) on p. 4, p. 3](<https://arxiv.org/pdf/2010.15268v1#page=3>) — A model-based greedy procedure cycles with a fixed partition when its value fit weights states by the current policy’s visitation frequencies.
- **Kemertas & Jepson · 14 Nov 2022** · [Theorem 3.8, p. 7](<https://arxiv.org/pdf/2202.02881v3#page=7>) — A conservative update bounds the change between consecutive policies and controls the asymptotic value-loss bound. The theorem permits policy oscillation.
- **Forghieri et al. · May 2024** · [Progressive Disaggregation Policy Iteration convergence following Proposition 7, p. 7](<https://lepennec.perso.math.cnrs.fr/Preprint/RL/2024-ICAPS-FCHLP.pdf#page=7>) — Progressive disaggregation policy iteration converges by splitting groups and retaining the value estimate across policy evaluations. It uses value-based splitting of the current partition.

The groups come from the current policy’s distances at each round. A method that evaluates and improves exclusively on a fixed aggregate MDP has a different update rule.

## Source

Mete Kemertas, Allan Jepson · [Approximate Policy Iteration with Bisimulation Metrics](<https://arxiv.org/pdf/2202.02881v3#page=4>) · TMLR 2022, arXiv 2202.02881v3 · Section 3, policy oscillation, with Theorem 3.5 on p. 6 and Algorithm 1 on p. 30, p. 4.

[Original formulation · 6 February 2022 preprint, p. 3](<https://arxiv.org/pdf/2202.02881v1#page=3>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-150) · [All questions](../../../README.md)
