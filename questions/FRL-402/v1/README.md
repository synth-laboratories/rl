# Is the fourth-power horizon cost of local policy planning necessary?

FRL-402 · Revision 1 · Open question · Posed 27 Oct 2022 · [FrontierRL](https://frontierrltheory.com/questions/frl-402.html)

Planning › Approximate policy iteration · Local-access simulator · Horizon query dependence

A planner can learn from a simulator which permits revisiting states already discovered. How does the number of simulator queries depend on the discount horizon when action values are only approximately linear?

## Formulation

Consider a discounted MDP with measurable state space, finite action set, rewards in [0,1], initial state s₀ and known discount γ in (0,1). Set H=1/(1−γ). The planner knows d and supplied positive norm bounds L and B. A d-dimensional feature map φ has Euclidean norm at most L. For every deterministic stationary policy π its discounted action values differ uniformly by at most ε from a linear predictor φ(s,a)ᵀθπ with parameter norm at most B. The planner starts at s₀ and can query any action at an observed state, obtaining a fresh joint draw of reward and successor from the associated kernel. Features are available at observed states. Given positive tolerance ε and confidence δ in (0,1), it must output a deterministic stationary policy of value loss at s₀ at most Õ(ε√d H) with probability at least 1−δ.

$$
N_{\mathrm{queries}}=\widetilde O(dH^b/\varepsilon^2)
$$

What is the infimum achievable effective-horizon exponent b, uniformly over the stated models, parameters and initial states? The bound counts fresh simulator transitions in training, independently of the number of states and actions. Polylogarithmic factors may involve d, H, 1/ε, L, B and 1/δ. The source achieves b=4 when its positive input evaluation tolerance ω is set to ε, the case discussed in its open question. The output stationary policy may evaluate features at a state it subsequently encounters.

## What the evidence establishes

- **Weisz et al. · Dec 2022** · [Theorem 1.2, p. 3](<https://papers.nips.cc/paper_files/paper/2022/file/a3bfb116214815682a0d0d88ea95cd12-Paper-Conference.pdf#page=3>) — Confident approximate policy iteration attains the displayed accuracy with fourth-power horizon dependence using only local simulator access.
- **Weisz et al. · Dec 2022** · [Theorem 1.4 and equation (2), p. 3](<https://papers.nips.cc/paper_files/paper/2022/file/a3bfb116214815682a0d0d88ea95cd12-Paper-Conference.pdf#page=3>) — For target policy error α, the lower bound includes a term of order d²H³/α² for worst-case expected query cost in its specified parameter regime, even with random simulator access. An exponential obstruction also applies to substantially finer accuracy under misspecification.
- **Yin et al. · Mar 2022** · [Table 2 and Section 5, Theorems 6 and 7, p. 11](<https://proceedings.mlr.press/v167/yin22a/yin22a.pdf#page=11>) — Earlier local-access methods incur either quadratic horizon dependence in their approximation loss or a fifth-power horizon query cost with a fourth-power inverse approximation tolerance.

The question keeps local training access and approximate realization of all deterministic stationary policy values.

## Source

Gellért Weisz, András György, Tadashi Kozuno, Csaba Szepesvári · [Confident Approximate Policy Iteration for Efficient Local Planning in qπ-realizable MDPs](<https://papers.nips.cc/paper_files/paper/2022/file/a3bfb116214815682a0d0d88ea95cd12-Paper-Conference.pdf#page=10>) · NeurIPS 2022 · Section 5, Conclusion, first paragraph, p. 10.

[Original formulation · October 2022 preprint, p. 11](<https://arxiv.org/pdf/2210.15755v1#page=11>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-402) · [All questions](../../../README.md)
