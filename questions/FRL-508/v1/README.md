# When can a new world model break ties without reversing a ranking?

FRL-508 · Revision 1 · Open question · Posed 15 May 2026 · [FrontierRL](https://frontierrltheory.com/questions/frl-508.html)

Planning › Model exploitation · Finite policy sets · Policy rankings

A planner chooses from a fixed list of policies. Can replacing the world model break a tie without ever making the planner strictly prefer a policy that the other model ranks lower?

## Formulation

Fix a finite state set, a finite action set with at least two actions, an initial distribution, a real reward for each state and action, and a discount γ in [0,1). Fix a finite set Π of stationary randomized policies. Each candidate transition kernel must make every state reachable from the initial distribution under some choice of actions. For kernel P write J_P(π) for the expected discounted sum of rewards under π and Δ_P(π,σ)=J_P(π)−J_P(σ).

$$
\Delta_P(\pi,\sigma)\,\Delta_Q(\pi,\sigma)\ge 0\quad\text{for all }\pi,\sigma\in\Pi
$$

Give necessary and sufficient structural conditions on the fixed task and policy set for two kernels P and Q to satisfy the displayed inequalities, with both return functions nonconstant on Π and with different weak orderings. In particular, some pair must tie under exactly one kernel. The authors seek a closed-form criterion in terms of the task and the policies.

## What the evidence establishes

- **Skalse et al. · 5 Mar 2025** · [Theorem 1 and Theorem 2 on p. 7, p. 6](<https://arxiv.org/pdf/2209.13085v2#page=6>) — Skalse and colleagues vary the reward while holding the dynamics fixed. They separate policy classes containing an open set from finite lists. The finite-list statement needs the geometric qualification below.
- **Bhamidipaty et al. · 7 Nov 2026** · [Proposition 2 and corrected Theorem S2 on p. 3, p. 5](<https://arxiv.org/pdf/2605.15960v3#page=5>) — With one fixed kernel, collinear discounted visit counts preclude a nonconstant pair of rewards with different rankings and no strict reversal. Noncollinearity restores the finite-set reward result.
- **Bhamidipaty et al. · 7 Nov 2026** · [Appendix B, Counterexample 2, p. 14](<https://arxiv.org/pdf/2605.15960v3#page=14>) — In a two-state task the visit counts are noncollinear under every kernel. All kernels still rank the same three policies in the same order.
- **Bhamidipaty et al. · 7 Nov 2026** · [Corollary 1, p. 7](<https://arxiv.org/pdf/2605.15960v3#page=7>) — If the policy set contains an open subset, two nonconstant return functions with different orders must reverse a strict comparison. The finite-list case falls outside this corollary.

Both kernels are free to vary. The reward stays fixed. A bound on the size of a possible reversal or a test for one supplied pair of kernels answers a different question.

## Source

Logan Mondal Bhamidipaty, Esmeralda S. Whitammer, David Abel, Mykel J. Kochenderfer, Subramanian Ramamoorthy · [Imperfect World Models are Exploitable](<https://arxiv.org/pdf/2605.15960v3#page=5>) · arXiv 2605.15960v3 · Section 3.2.2, Open Question 1, p. 5.

[Original formulation · May 2026 preprint, Question 1, p. 5](<https://arxiv.org/pdf/2605.15960v1#page=5>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-508) · [All questions](../../../README.md)
