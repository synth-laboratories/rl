# Which transition kernels give the same optimal actions for every state reward?

FRL-854 · Revision 1 · Open question · Adapted from the formulation of 7 Aug 2026 · [FrontierRL](https://frontierrltheory.com/questions/frl-854.html)

Representation learning › Transition identifiability · Optimal actions for all state rewards · Equivalence of transition kernels

Two discounted MDPs can agree on every optimal action for every state-only reward while predicting different next states. Can all transition kernels with that behavior be parameterized directly?

## Formulation

Fix a finite labeled state space S, nonempty finite labeled action sets A(s), a shared discount γ in (0,1), and a stochastic transition kernel P. For each real state reward r:S→ℝ and each state s, Opt_{P,r}(s) is the entire set of optimal actions for the discounted problem at s. The compared kernel Q uses the same state and action labels, discount and reward r. Tied actions are part of the data.

$$
\mathcal E_{\mathrm s}(P)=\{Q:\operatorname{Opt}_{P,r}(s)=\operatorname{Opt}_{Q,r}(s)\ \text{for all } r\in\mathbb R^S,\ s\in S\}.
$$

Give a direct parameterization of the stochastic transition kernels in the displayed class for each P, comparable in purpose to the parameterization for state–action rewards in equation (19). Theorem 5.2 already gives an exact test by comparing each deterministic stationary policy’s optimal-reward region. The question asks for a description of the admissible kernels themselves.

## What the evidence establishes

- **Batra · 7 Aug 2026** · [Section 5, Lemma 5.1 and Theorem 5.2, pp. 10–11, p. 10](<https://arxiv.org/pdf/2608.07301v1#page=10>) — Gives an exact finite test by equality of labeled deterministic-policy reward cones, using a finite set of inequalities for each policy.
- **Batra · 7 Aug 2026** · [Corollary 3.5 and equation (19), p. 6; Example 5.4, pp. 11–12, p. 6](<https://arxiv.org/pdf/2608.07301v1#page=6>) — Provides the comparison parameterization for state–action rewards. The example shows that equality of optimal actions under all state-only rewards can hold outside that class.
- **Richens et al. · 20 Oct 2025** · [Theorem 1, p. 4; §4 and Appendix A.6, p. 4](<https://arxiv.org/pdf/2506.01622v5#page=4>) — Recovers transition information from regret-bounded behavior on composite trajectory goals. Those probes reveal different information from optimal actions under stationary state rewards.

A parameterization for state–action rewards describes a generally smaller class. The target preserves optimal-action sets at every state in the original reward coordinates, including ties. It does not assume a relabeling, a change of discount, numerical values, or access to transitions as observations.

## Source

Neal Batra · [From Optimal Actions to World Models: Identifiability of Transition Kernels in Discounted MDPs](<https://arxiv.org/pdf/2608.07301v1#page=13>) · arXiv 2608.07301v1 · Section 6, A direct parameterization for state rewards, p. 13. Definition 2.1(ii), p. 3. Theorem 5.2, pp. 10–11.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-854) · [All questions](../../../README.md)
