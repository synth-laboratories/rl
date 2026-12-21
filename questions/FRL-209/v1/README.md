# Can we decide bisimilarity of two state distributions in polynomial time?

FRL-209 · Revision 1 · Open question · Posed 22 Sept 2019 · [FrontierRL](https://frontierrltheory.com/questions/frl-209.html)

Representation learning › Predictive state abstraction · Finite labelled processes · Exact decision complexity

A labelled decision process chooses a probabilistic move and then emits a label. How quickly can we check whether two starting distributions can keep matching each other after every possible label?

## Formulation

Take two finite labelled Markov decision processes with the same finite label alphabet. Each state has a nonempty finite list of moves, each a joint distribution over an emitted label and a successor state. Move probabilities and the two initial distributions are binary-encoded rationals. A local strategy chooses an arbitrary randomized mixture of moves separately at each state. After a label, keep the successor mass associated with that label. The relation pairs subdistributions of equal mass. For each local strategy on either side there must be one reply on the other side whose successors are related for every label. Decide whether the two initial distributions lie in the largest such relation.

$$
\mathrm{DISTBISIM}=\{(D,E):\mu_0^D\sim\mu_0^E\}\in\mathrm P
$$

Ask for the exact complexity in the bit length of the rational input. The authors ask whether the problem is in P or is coNP-complete. Each reply must be chosen before testing any label, and the same condition applies to every resulting pair of subdistributions.

## What the evidence establishes

- **Fijalkow et al. · 3 Jun 2020** · [Theorem 5.9, p. 24](<https://lmcs.episciences.org/6528/pdf#page=24>) — For two general labelled MDPs, a polynomially verifiable certificate of non-equivalence puts the equivalence decision in coNP.
- **Fijalkow et al. · 3 Jun 2020** · [Theorem 5.12, with Proposition 5.3 on p. 19, p. 26](<https://lmcs.episciences.org/6528/pdf#page=26>) — When one process has exactly one move per state, distribution bisimilarity reduces to trace refinement with that Markov chain on the right. The resulting test is in NC and hence in polynomial time.
- **Bonchi et al. · 23 Jul 2021** · [Proposition 7.3 and Corollary 7.7, pp. 24–25, p. 24](<https://lmcs.episciences.org/7697/pdf#page=24>) — For probabilistic automata with action-indexed label transitions, equivalent distributions admit finite proofs using congruence closure. This result yields decidability for rational probabilities under their semantics.
- **Fatmi et al. · 11 Sept 2026** · [Theorem 11, with Theorem 16 on p. 11, p. 10](<https://arxiv.org/pdf/2609.13401v1#page=10>) — In a state-labelled Markov chain, two initial distributions can be compared under every support-compatible transition assignment in NL. The version asking for some assignment is complete for the existential theory of the reals. Each assignment is shared by both distributions.

Selecting a label before the reply, testing equivalence of individual states, or fixing a single policy on each side defines a different comparison.

## Source

Nathanaël Fijalkow, Stefan Kiefer, Mahsa Shirmohammadi · [Trace Refinement in Labelled Markov Decision Processes](<https://lmcs.episciences.org/6528/pdf#page=27>) · Logical Methods in Computer Science 16(2) · Section 6, Conclusions, and Section 5.1, p. 18, p. 27.

[Explicit complexity question · September 2019 revision, p. 27](<https://arxiv.org/pdf/1510.09102v4#page=27>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-209) · [All questions](../../../README.md)
