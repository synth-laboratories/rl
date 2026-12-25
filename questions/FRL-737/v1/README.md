# How tightly can Generalized Policy Improvement compress the minimal ε-optimal policy basis relative to the ε-Convex Coverage Set, and what is the computational approximability of optimal k-policy GPI library selection?

FRL-737 · Revision 1 · Open question · Adapted from the formulation of 22 Jun 2022 · [FrontierRL](https://frontierrltheory.com/questions/frl-737.html)

Successor representations › Successor features and GPI basis compression · Discounted multi-task MDPs with d-dimensional linear cumulants · Minimal ε-GPI basis size and k-selection approximability

Every published transfer bound for Successor Features with Generalized Policy Improvement (SF+GPI) bounds GPI regret by single-policy Convex Coverage Set (CCS) error, discarding GPI's state-wise policy stitching. Both the worst-case compression ratio between minimal ε-GPI and ε-CCS bases and the computational complexity of optimal k-policy GPI library selection remain open.

## Formulation

Consider a discounted MDP family M_φ = {(S, A, P, r_w, γ) : r_w(s, a, s') = φ(s, a, s')^T w, w in W} with known d-dimensional cumulants φ (‖φ‖_2 ≤ φ_max) and compact task space W = Δ_{d−1}. For a finite policy library Π = {π_1, ..., π_k} with exact successor features ψ^{π_i}, the GPI policy is π_GPI(s; w, Π) in argmax_a max_{π in Π} ψ^π(s, a)^T w. Let L_GPI(Π) = sup_{w in W} (V_w*(μ) − V_w^{π_GPI(·;w,Π)}(μ)), let N_GPI(ε; M_φ) = min{|Π| : L_GPI(Π) ≤ ε}, and let N_CCS(ε; M_φ) be the minimal ε-Convex Coverage Set size under single-policy selection.

$$
N_{\mathrm{GPI}}(\varepsilon;\mathcal{M}_{\phi})\le N_{\mathrm{CCS}}(\varepsilon;\mathcal{M}_{\phi}),\qquad \Pi_k^*\in\arg\min_{|\Pi|\le k}\sup_{w\in\mathcal{W}}\bigl[V_w^*(\mu)-V_w^{\pi_{\mathrm{GPI}}(\cdot;w,\Pi)}(\mu)\bigr].
$$

First, what are the tight worst-case bounds on N_GPI(ε; M_φ) and the compression ratio N_CCS(ε) / N_GPI(ε) in general discounted stochastic MDPs—specifically, can GPI stitching beat the exponential-in-d curse of ε-covering W? Second, even with known tabular dynamics P, what is the computational complexity and tight polynomial-time approximation ratio of selecting an optimal k-policy GPI library Π_k*?

## What the evidence establishes

- **Barreto et al. · Dec 2017** · [Section 4.1, Theorem 1, p. 5, and Section 4.2, Theorem 2, p. 6, p. 6](<https://proceedings.neurips.cc/paper_files/paper/2017/file/350db081a661525235354dd3e19b8c05-Paper.pdf#page=6>) — Proves GPI monotonicity and bounds SF+GPI transfer regret via nearest-neighbor task distance min_j ‖w − w_j‖, without quantifying multi-policy stitching compression.
- **Alver & Precup · 30 Dec 2021** · [Section 3, Theorem 1, p. 4, p. 4](<https://arxiv.org/pdf/2112.15025v1#page=4>) — Constructs an O(d)-size independent policy basis achieving exact GPI optimality, but strictly restricted to deterministic undiscounted MDPs.
- **Alegre et al. · 22 Jun 2022** · [Section 3.1, Equation (8), p. 4, and Section 3.2, Theorems 3.2 and 3.5, p. 5, p. 4](<https://arxiv.org/pdf/2206.11326v1#page=4>) — Poses optimal policy-set selection for GPI as an open problem and proves CCS-based optimality guarantees via SFOLS without bounding GPI's compression over CCS.
- **Reinke & Alameda-Pineda · 2 Aug 2023** · [Section 5, p. 10, p. 10](<https://arxiv.org/pdf/2110.15701v4#page=10>) — Generalizes successor features to Successor Feature Representations and confirms that optimally selecting a bounded policy subset for GPI remains open.

Transfer bounds that reduce GPI error to single-policy CCS coverage, O(d) basis constructions restricted to deterministic undiscounted MDPs, or online preference-free MOMDP bounds without GPI stitching do not settle general discounted GPI compression or k-library selection complexity.

## Source

Lucas N. Alegre, Ana L. C. Bazzan, Bruno C. da Silva · [Optimistic Linear Support and Successor Features as a Basis for Optimal Policy Transfer](<https://arxiv.org/pdf/2206.11326v1#page=4>) · arXiv 2206.11326v1 · Section 3.1, Equation (8), p. 4, and Section 3.2, Theorems 3.2 and 3.5, p. 5.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-737) · [All questions](../../../README.md)
