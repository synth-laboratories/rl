# Can robust planning with hidden states and changing transitions use polynomial space?

FRL-419 · Revision 1 · Open question · Posed 19 Oct 2026 · [FrontierRL](https://frontierrltheory.com/questions/frl-419.html)

Partial observability › Robust hidden-state planning · Dynamic transition uncertainty · Exact threshold complexity

When an adversary chooses one of finitely many models for the whole episode, exact planning admits a polynomial-space algorithm with a unary horizon. What is the complexity when an adversarial environment can choose transition probabilities anew after each action?

## Formulation

The input gives finite state and action sets, a specified starting state s₀, separate deterministic state-to-observation maps for the agent and environment, and rational transition rewards r(s,a,s′). For every state-action pair, it lists the rational vertices of a nonempty polytope of successor distributions. Admissible transition kernels form the product of these polytopes. At step t the agent draws an action from a distribution prescribed by the sequence of its own observations. The environment selects a new complete kernel using its own observation sequence and the agent’s current action. The selected kernel may prescribe distinct rows for states with the same observation. Sample sₜ₊₁ from the row for the actual state and action. Past actions and rewards enter either strategy only insofar as encoded by its observation sequence.

$$
\sup_{\sigma}\inf_{\pi} \mathbb E^{\sigma,\pi}\left[\sum_{t=0}^{N-1} r(s_t,a_t,s_{t+1})\right]\ge c
$$

Given a rational threshold c and horizon N, is deciding the displayed inequality PSPACE-complete, meaning complete for the class of problems decidable in polynomial space under polynomial-time reductions? The authors ask for the exact complexity beyond PSPACE-hardness. The expectation criterion, non-strict threshold, and unary encoding of N explicitly select the ordinary finite-horizon case. Other numeric input data are encoded in binary. Complexity is measured in the length of the complete model description, horizon and threshold.

## What the evidence establishes

- **Latha et al. · 19 Oct 2026** · [Theorem 2, with Appendix C.3 on p. 39, p. 12](<https://arxiv.org/pdf/2610.26568v1#page=12>) — The finite-horizon non-strict expected-reward threshold is PSPACE-hard already for ordinary partially observable models, recovered here by giving each state-action pair a singleton uncertainty set. The reduction uses a polynomial horizon.
- **Latha et al. · 19 Oct 2026** · [Proposition 1(a), expectation case, with Appendix C.6 on pp. 43–46, p. 13](<https://arxiv.org/pdf/2610.26568v1#page=13>) — The exact threshold is decidable by representing both players’ finite observation-history strategy tables in a sentence over the real numbers. These tables are explicitly expanded with no matching polynomial-space bound in the original model size.
- **Latha et al. · 19 Oct 2026** · [Theorem 1, pp. 9–10, p. 9](<https://arxiv.org/pdf/2610.26568v1#page=9>) — The authors obtain logarithmic-space reductions in both directions between this robust model and their alternating-control stochastic games, using state-indexed prescriptions for the minimizing player. The reductions preserve the finite-horizon total-reward law, with the forward construction doubling the horizon.
- **Brice et al. · 13 Nov 2026** · [Theorem 1, with model on pp. 3–5 and open direction on p. 3, p. 7](<https://arxiv.org/pdf/2605.07537v2#page=7>) — The exact unary-horizon threshold is PSPACE-complete in a multi-environment model where the adversary chooses the initial state once and all subsequent dynamics are fixed. There the agent’s strategy can remember its actions. The authors identify the extension to an opponent acting in each round as open.

The model uses independently chosen state-action transition rows, observation-only strategic histories and a unary horizon. Coupling rows, imposing full action-history recall or allowing only a single initial model choice changes the problem.

## Source

Durgam Latha, Dion Reji, Đorđe Žikelić, Shankaranarayanan Krishna · [Reward Objectives for Robust (PO)MDPs: A Law-Preserving Equivalence with (Partially Observable) Games](<https://arxiv.org/pdf/2610.26568v1#page=14>) · arXiv 2610.26568v1 · Section 7, first open problem, with Sections 2.1 and 3 on pp. 3–6, p. 14.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-419) · [All questions](../../../README.md)
