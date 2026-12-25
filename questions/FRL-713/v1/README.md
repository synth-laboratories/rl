# Does general-norm convex body chasing admit a poly(d, T)-time O(d)-competitive algorithm, can nested Euclidean chasing drop √log d, and what is the sharp rate for non-quadratic-growth SOCO?

FRL-713 · Revision 1 · Open question · Adapted from the formulation of 23 Oct 2026 · [FrontierRL](https://frontierrltheory.com/questions/frl-713.html)

Optimization › Convex body chasing and smoothed online optimization · Online convex sets and hitting costs in general norms · Competitive ratio and per-step runtime

Recent breakthroughs settled the information-theoretic competitive ratio of general convex body chasing at Θ(d) in every ℓp norm and pinned dimension-free smoothed online convex optimization under λ-quadratic growth. Polynomial-time O(d)-competitive general-norm chasing, removing √log d in nested Euclidean chasing, and non-quadratic-growth SOCO remain open.

## Formulation

Fix a norm ‖·‖ on ℝ^d and starting point x_0 in ℝ^d. In convex body chasing (CBC), closed convex sets K_1, ..., K_T ⊆ ℝ^d arrive online via separation oracles and the learner picks x_t in K_t paying ‖x_t − x_{t-1}‖; in nested CBC, K_1 ⊇ ... ⊇ K_T. In convex function chasing / SOCO, nonnegative convex hitting costs f_t arrive online and the learner pays f_t(x_t) + ‖x_t − x_{t-1}‖, possibly under p-th order Hölderian growth f_t(x) − f_t(v_t) ≥ (λ/p) ‖x − v_t‖_2^p for p strictly exceeding 2.

$$
\mathrm{CR}_{\mathrm{poly}}^{\|\cdot\|}(d)=O(d),\qquad \Omega(\sqrt{d})\le \mathrm{CR}_{\mathrm{nested}}^{\ell_2}(d)\le O\!\bigl(\sqrt{d\log d}\bigr),\qquad \mathrm{CR}_{\mathrm{SOCO}}(d,\lambda,p).
$$

Does there exist a poly(d, T)-time algorithm achieving O(d) competitiveness for general CBC and CFC in every normed space (ℝ^d, ‖·‖)? In nested Euclidean CBC, is the optimal competitive ratio Θ(√d) or Θ(√(d log d))? In SOCO with p-th order Hölderian growth for p strictly above 2 or smooth convex costs without quadratic growth, what is the sharp dependence on d, λ, and p?

## What the evidence establishes

- **Bubeck et al. · 2 Nov 2018** · [Section 2, Theorem 2.1, p. 3, and Section 3, Theorem 3.3, p. 5, p. 5](<https://arxiv.org/pdf/1811.00999v1#page=5>) — Proves O(√(d log d)) competitiveness for nested Euclidean convex body chasing via the Steiner point against an Ω(√d) lower bound, leaving the √log d gap open.
- **Argue et al. · 28 May 2019** · [Abstract & Section 1, pp. 1–2, p. 1](<https://arxiv.org/pdf/1905.11877v1#page=1>) — Constructs an efficient O(min{d, √(d log T)})-competitive algorithm for general convex body chasing restricted to the Euclidean ℓ2 norm.
- **Sellke · 28 May 2019** · [Section 4, Theorem 4.1, p. 6, p. 6](<https://arxiv.org/pdf/1905.11968v1#page=6>) — Establishes an information-theoretic (d + 1)-competitive algorithm in arbitrary norms via the functional Steiner point, requiring high-dimensional integration without polynomial per-step runtime.
- **Zhang et al. · 17 Oct 2026** · [Section 3, Theorems 1–4, pp. 10–12, and Section 7, p. 36, p. 36](<https://arxiv.org/pdf/2610.24370v1#page=36>) — Unifies competitive ratio, dynamic regret with switching costs, and best-of-both-worlds guarantees for α-polyhedral and λ-quadratic-growth SOCO while leaving non-convex and weaker-growth regimes open.
- **Christianson · 23 Oct 2026** · [Section 1, Theorem 1, p. 2, and Section 4, p. 12, p. 2](<https://arxiv.org/pdf/2610.32670v1#page=2>) — Proves an Ω(d) lower bound for general convex body chasing in every ℓp norm with p in [1, ∞), matching Sellke's O(d) bound and isolating polynomial-time general-norm chasing.
- **He et al. · 5 Nov 2026** · [Section 1.1, Theorems 1–2 & Corollary 3, pp. 3–4, p. 3](<https://arxiv.org/pdf/2611.08078v1#page=3>) — Resolves optimal dimension-free competitive ratios for chasing convex functions with λ-quadratic growth via Clipped Proximal Descent and R-OBD, leaving weaker non-quadratic growth open.

Exponential-time functional Steiner point evaluations, polynomial-time O(d) algorithms restricted to Euclidean ℓ2, or dimension-free SOCO guarantees assuming strong convexity or λ-quadratic growth do not resolve these gaps.

## Source

Nicolas Christianson · [A Linear Lower Bound for Convex Body Chasing in Every ℓp Norm](<https://arxiv.org/pdf/2610.32670v1#page=2>) · arXiv 2610.32670v1 · Section 1, Theorem 1, p. 2, and Section 4, p. 12.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-713) · [All questions](../../../README.md)
