# Does weakly optimal continual learning of linear regression slabs in ℝ^d (d ≥ 2) force memory growth with the task count T under a finite-precision bit model?

FRL-813 · Revision 1 · Open question · Adapted from the formulation of 17 Dec 2026 · [FrontierRL](https://frontierrltheory.com/questions/frl-813.html)

Learning theory › Finite-precision memory limits of continual learning · Weakly optimal continual learning of linear regression slabs in ℝ^d (d ≥ 2) · Bit-model state memory growth with task count T versus poly(d, b) summaries

A December 2026 Lean 4 audit disproved the widely cited ICML 2020 set-theoretic perfect-memory theorem for continual learning, showing that 1D intervals need zero auxiliary memory while discrete Boolean clauses need Ω(Tn) bits. Whether continuous linear regression slabs |y − θ^T x| ≤ ε in ℝ^d for d ≥ 2 force bit-model memory to grow with T remains open.

## Formulation

In a continual learning setting (Θ, P, C, Q) with task feasible sets SAT(P̂) = {θ in Θ : C(θ, P̂) = 1} and joint intersection SAT_{1:t} = ⋂_{i=1}^t SAT(P̂_i), an algorithm maintaining state (θ_t, I_t) in Θ × I is weakly optimal if its update depends on P̂_t only through SAT(P̂_t) and outputs θ_t in SAT_{1:t} whenever SAT_{1:t} is nonempty. Under a finite-precision b-bit discretization of continuous parameters Θ_b ⊂ [−R, R]^d with d ≥ 2, consider the canonical geometric family Q_slab^(d,ε) of linear regression slabs SAT(x, y) = {θ in [−R, R]^d : |y − θ^T x| ≤ ε}.

$$
B^*_{\mathrm{weak}}(T,d,\varepsilon,b):=\inf_{\mathcal{A}\ \mathrm{weakly\ opt.}\ \mathrm{on}\ \mathcal{Q}_{\mathrm{slab}}^{(d,\varepsilon)}}\log_2|\Theta_b\times\mathcal{I}|=\omega_T(\mathrm{poly}(d,b))\ \text{vs.}\ O(\mathrm{poly}(d,b))\quad(d\ge 2).
$$

Under a finite-precision bit model for continuous parameters in ℝ^d with d ≥ 2, does weakly optimal continual learning over ε-tube linear regression slabs require state memory growing unboundedly with the number of tasks T (such as Θ(T · f(d, ε, b)) or matching polytope-facet complexity), or can fixed-size poly(d, b)-bit geometric summaries achieve weak optimality for arbitrarily many tasks?

## What the evidence establishes

- **Knoblauch et al. · 9 Jun 2020** · [Example 1 and Theorems 1–2, pp. 3–5, p. 4](<https://arxiv.org/pdf/2006.05188v1#page=4>) — Introduced the continual-learning feasible-set and slab/polytope framework claiming NP-hardness and perfect memory, whose set-theoretic cardinality argument was later shown to be flawed.
- **Chen et al. · 22 Apr 2022** · [Theorem 1.1, p. 3, p. 3](<https://arxiv.org/pdf/2204.10830v1#page=3>) — Proves a worst-case Ω(kdb/ε)-bit memory lower bound for single-pass continual learning over specially crafted finite-field VC-dimension-d classes rather than continuous Euclidean linear slabs.
- **Knoblauch & Diethe · 17 Dec 2026** · [Definition 2.4, p. 3, Theorem 4.3, p. 5, Proposition 5.8, p. 7, and Section 6.4, p. 9, p. 9](<https://arxiv.org/pdf/2612.28835v1#page=9>) — Machine-checks the repaired weak-optimality state-separation theorem in Lean 4, proving O(1) memory for 1D intervals and axis-aligned boxes and Ω(Tn) bits for Boolean clauses, while explicitly posing d ≥ 2 linear slabs under a bit model as open.

Uncountable real-valued encoding tricks over ℝ^d, zero-memory clamping results for d = 1 intervals or axis-aligned boxes, discrete Boolean-clause lower bounds, or adversarial finite-field VC-class constructions do not resolve finite-precision bit-model memory growth for Euclidean linear slabs in dimension d ≥ 2.

## Source

Jeremias Knoblauch, Tom Diethe · [Optimal continual learning, revisited: a machine-checked audit of Optimal Continual Learning has Perfect Memory and is NP-hard, and what it means in practice](<https://arxiv.org/pdf/2612.28835v1#page=9>) · arXiv 2612.28835v1 · Definition 2.4, p. 3, Theorem 4.3, p. 5, Proposition 5.8, p. 7, and Section 6.4, p. 9.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-813) · [All questions](../../../README.md)
