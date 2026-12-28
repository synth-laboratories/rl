# When must policy-preserving reward shaping come from a potential?

FRL-847 · Revision 1 · Open question · Adapted from the formulation of 20 Aug 2022 · [FrontierRL](https://frontierrltheory.com/questions/frl-847.html)

Planning › Reward shaping · Known transition graph · Policy invariance for every compatible kernel

A potential difference can be added to a discounted reward without changing its optimal policies. Jenner, van Hoof, and Gleave prove a converse for transition graphs with distinguishing actions. They ask how far the graph assumptions behind that converse can be weakened.

## Formulation

Let G=(S,A,E,γ) have finite state and action sets, a fixed discount γ in (0,1), and a set E of allowed triples (s,a,s′). At each state allow the actions with nonempty successor sets, and assume every state has at least one such action. A stationary transition kernel P is compatible when each available state-action row is a probability distribution supported on its allowed successors. Write Opt_{P,μ}(R) for the set of policies maximizing the expected infinite discounted return under base reward R:E→ℝ from initial law μ. Let U(G) be the set of terms F:E→ℝ for which Opt_{P,μ}(R+F)=Opt_{P,μ}(R) for every compatible P, every initial law μ, and every base reward R. For a state potential Φ:S→ℝ write (∇_γΦ)(s,a,s′)=γΦ(s′)−Φ(s) on E.

$$
\mathcal U(G)=\bigl\{\nabla_\gamma\Phi:\Phi\colon S\to\mathbb R\bigr\}
$$

Give necessary and sufficient conditions on the allowed transition graph and fixed discount for U(G) to consist exactly of the discounted gradients. Potential gradients always belong to U(G). The desired condition should identify the graphs on which universal invariance forces a single state potential on all allowed edges.

## What the evidence establishes

- **Ng et al. · 1999** · [Theorem 1, PDF p. 4, p. 4](<https://people.eecs.berkeley.edu/~pabbeel/cs287-fa09/readings/NgHaradaRussell-shaping-ICML1999.pdf#page=4>) — The classical result characterizes additive shaping that preserves optimality for arbitrary rewards and unrestricted transition kernels with at least two actions. It gives the corresponding complete-graph case.
- **Jenner et al. · 2 Dec 2022** · [Theorem 3 and Definition 6, PDF p. 5, with Proposition 2 on p. 4, p. 5](<https://arxiv.org/pdf/2208.09570v2#page=5>) — Theorem 3 states that distinguishing actions suffice for the converse. Proposition 2 identifies conservative transition rewards with discounted gradients of bounded state potentials.
- **Jenner et al. · 2 Dec 2022** · [Appendix D.1, Proposition 16, PDF p. 14, and Appendix E.1, Lemma 19, p. 16, p. 14](<https://arxiv.org/pdf/2208.09570v2#page=14>) — For a supplied shaping term, universal invariance is equivalent to all policies being optimal under that term alone in every compatible MDP. Lemma 19 also gives action independence on allowed parallel edges.

The same term F must work across the entire family of kernels and rewards. A compatible kernel may give probability zero to an allowed edge. All ties in the optimal-policy set matter. The finite-graph restriction and the requested exact graph criterion specify the authors’ extension question. A behavioral restatement that still quantifies over all kernels and policies does not give the requested graph criterion.

## Source

Erik Jenner, Herke van Hoof, Adam Gleave · [Calculus on MDPs: Potential Shaping as a Gradient](<https://arxiv.org/pdf/2208.09570v2#page=8>) · arXiv 2208.09570v2, 2 December 2022 · Section 6, first future-work paragraph, PDF p. 8, following Proposition 2 and Theorem 3.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-847) · [All questions](../../../README.md)
