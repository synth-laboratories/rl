# Which bisimilarity distances stay continuous when the transition graph is fixed?

FRL-301 · Revision 1 · Open question · Posed 25 Jun 2026 · [FrontierRL](https://frontierrltheory.com/questions/frl-301.html)

Markov chains › Behavioral metrics · Fixed transition support · Continuity of bisimilarity distance

An estimate of transition probabilities can change how different two states appear, even when all possible moves stay the same. Which pairs have a stable undiscounted distance?

## Formulation

Take a finite Markov chain with a fixed set of state labels and transition matrix P, and choose two states s and t. A stationary coupling policy chooses a joint successor law at each ordered pair of states, with the two corresponding transition rows as marginals. Write dₚ(s,t) for the minimum, over such policies started at (s,t), of the probability of ever encountering a pair with different labels. Perturb P to another stochastic matrix Q on the same states. Keep the labels fixed and require each row of Q to be positive in exactly the same positions as the corresponding row of P. Measure changes by the maximum rowwise one-norm difference.

$$
Q\to P,\quad \operatorname{supp}(Q)=\operatorname{supp}(P)\ \Longrightarrow\ d_Q(s,t)\to d_P(s,t)
$$

Which reference chains and pairs satisfy the displayed continuity condition? Seek a structural criterion in terms of the reference chain and its admissible couplings, in the spirit of the paper’s criterion for unrestricted perturbations. The pair may have any distance, including zero.

## What the evidence establishes

- **Fatmi et al. · 24 Aug 2026** · [Section 5, Theorem 17, p. 8](<https://drops.dagstuhl.de/storage/00lipics/lipics-vol391-concur2026/LIPIcs.CONCUR.2026.34/LIPIcs.CONCUR.2026.34.pdf#page=8>) — For unrestricted perturbations, continuity is equivalent to the existence of a coupling policy that reaches the diagonal with probability one minus the reference distance. The condition is also sufficient when perturbations preserve support.
- **Fatmi et al. · 21 May 2025** · [Example 5, pp. 5–7, Figure 1c on p. 6, p. 5](<https://arxiv.org/pdf/2505.15290v1#page=5>) — Two repeated coin-flip processes have distance zero at a fair reference law and distance one after a perturbation that preserves their transition graph.
- **Fatmi et al. · 11 Sept 2026** · [Definition 2 on p. 6, Theorem 9 on p. 9 and Appendix A.1 on p. 16, p. 9](<https://arxiv.org/pdf/2609.13401v1#page=9>) — It is NL-complete to decide whether two states stay exactly bisimilar under every reassignment that adds no new edges. The theorem permits deleted edges and concerns pairs whose distance stays zero throughout the perturbation class.

The distance counts the event of ever seeing different labels, and the transition graph refers to the original labelled chain.

## Source

Syyeda Zainab Fatmi, Stefan Kiefer, David Parker, Franck van Breugel · [On the Continuity of the Probabilistic Bisimilarity Distance](<https://drops.dagstuhl.de/storage/00lipics/lipics-vol391-concur2026/LIPIcs.CONCUR.2026.34/LIPIcs.CONCUR.2026.34.pdf#page=16>) · CONCUR 2026 · Section 8, graph-preserving continuity, p. 16.

[Original full formulation · June 2026 preprint, p. 16](<https://arxiv.org/pdf/2606.27209v1#page=16>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-301) · [All questions](../../../README.md)
