# Can offline imitation learn faster with a nonconvex critic?

FRL-225 · Revision 1 · Open question · Posed 26 May 2025 · [FrontierRL](https://frontierrltheory.com/questions/frl-225.html)

Imitation learning › Value-based imitation · Offline expert occupancy samples · Expert samples for return accuracy

An offline imitation learner can match an expert’s return by fitting action values. Can it need fewer expert examples while controlling complexity by the covering number of the original critic class?

## Formulation

Use a finite discounted MDP with unknown transitions, hidden rewards in [0,1], discount γ below one and a fixed initial law. Observe n independent state-action pairs drawn from the normalized discounted occupancy of an arbitrary expert, who may be suboptimal or history dependent. The learner uses only those pairs and a supplied critic class Q, with sup norm at most 1/(1−γ). Assumption 2 requires Q to contain the action values of each policy obtained by applying softmax to scaled sums of critics in Q, at the paper’s iteration count and step size. Measure the expected gap in normalized discounted return. Write N∞(Q,r) for the sup-norm covering number at radius r.

$$
n(\varepsilon)\le\widetilde O\!\left(\varepsilon^{-(4-\alpha)}[1+\log\mathcal N_\infty(\mathcal Q,r_\varepsilon)]\right)\quad\text{for some }\alpha>0
$$

Can one offline learner reach expected gap at most ε uniformly under Assumption 2? The display makes a power improvement explicit and allows logarithmic factors in inverse accuracy and dependence on discount and action count. It retains the original class’s covering entropy at the radius r_ε used in Theorem 2, of order ε³ for fixed discount and action count. State count enters only through that entropy.

## What the evidence establishes

- **Moulin et al. · Dec 2025** · [Theorem 2, p. 7](<https://proceedings.neurips.cc/paper_files/paper/2025/file/e8aafe8b2b771540af5ee68c531b4fa9-Paper-Conference.pdf#page=7>) — SPOIL uses order ε⁻⁴ expert pairs times a logarithmic covering-number factor for general bounded critic classes.
- **Moulin et al. · Dec 2025** · [Appendix B.8, Corollary 1 and Remark 1, p. 27](<https://proceedings.neurips.cc/paper_files/paper/2025/file/e8aafe8b2b771540af5ee68c531b4fa9-Paper-Conference.pdf#page=27>) — The same algorithm already attains an inverse-square factor under Assumption 2 using the entropy of the convex hull, which can be much larger than that of the original class.
- **Moulin et al. · Dec 2025** · [Appendix B.9, Theorem 4, p. 30](<https://proceedings.neurips.cc/paper_files/paper/2025/file/e8aafe8b2b771540af5ee68c531b4fa9-Paper-Conference.pdf#page=30>) — For a finite critic class and at least three actions, the inverse-square guarantee has a factor linear in the class cardinality.
- **Viano et al. · 13 Nov 2026** · [Appendix I.3, Theorem I.2, p. 67](<https://arxiv.org/pdf/2607.29617v2#page=67>) — Interactive discounted Q-OVI uses an inverse-square number of queries with logarithmic class-size dependence for a finite critic class. It requires learner-occupancy samples and expert action queries at the sampled states.

The target charges only for offline expert pairs and keeps complexity tied to the supplied critic class.

## Source

Antoine Moulin, Gergely Neu, Luca Viano · [Inverse Q-Learning Done Right: Offline Imitation Learning in Qπ-Realizable MDPs](<https://proceedings.neurips.cc/paper_files/paper/2025/file/e8aafe8b2b771540af5ee68c531b4fa9-Paper-Conference.pdf#page=10>) · NeurIPS 2025 · Section 6, Better rates in the general case, p. 10.

[Original formulation · May 2025 preprint, p. 28](<https://arxiv.org/pdf/2505.19946v1#page=28>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-225) · [All questions](../../../README.md)
