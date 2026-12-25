# Can an asymmetric Hilbert or Finsler-quasimetric representation simultaneously achieve low-distortion embedding of directed temporal distances and linear zero-shot policy prompting?

FRL-744 · Revision 1 · Open question · Adapted from the formulation of 23 Feb 2024 · [FrontierRL](https://frontierrltheory.com/questions/frl-744.html)

Representation learning › Asymmetric Hilbert and Finsler foundation representations · Directed MDPs combining temporal quasimetrics and zero-shot prompting · Distortion versus zero-shot suboptimality trade-off

Hilbert Foundation Policies (HILP) leverage Hilbert-space duality so that distances encode temporal geometry while inner products drive zero-shot directional skill prompting. Once MDP transitions are asymmetric, symmetric Hilbert norms suffer distortion scaling with the asymmetry ratio—leaving open whether an asymmetric Hilbert/Finsler-quasimetric structure can preserve both low distortion and provable linear zero-shot prompting.

## Formulation

Consider a directed MDP M with optimal goal-reaching temporal quasimetric d*(s, g) = −V*(s; g), asymmetry ratio α(M) = sup_{s ≠ g} d*(s, g) / d*(g, s), and bounded downstream reward class R. HILP embeds states via φ : S → H targeting d*(s, g) = ‖φ(s) − φ(g)‖_H, learns directional skills π_z maximizing r_z(s, s') = ⟨φ(s') − φ(s), z⟩, and prompts zero-shot via linear regression z_r in argmin_z E_ρ[(r(s) − ⟨φ(s), z⟩)^2]. Consider replacing H with a d-dimensional representation φ : S → Z equipped with a latent quasimetric d_Z and dual prompting map r ↦ z_r in Z*.

$$
\sup_{s,g}\frac{d_{\mathcal{Z}}(\phi(s),\phi(g))}{d^*(s,g)}\le \kappa(d)\quad\wedge\quad \sup_{r\in\mathcal{R}}\bigl\|V_r^*-V_r^{\pi_{z_r}}\bigr\|_{\infty}\le C(\kappa(d),\gamma)\,\varepsilon_{\mathrm{lin}}(r).
$$

Does there exist an asymmetric Hilbert, Krein, Banach, or Randers–Finsler quasimetric representation paired with a dual directional skill-prompting map that achieves low temporal-distance distortion κ(d) without α(M) blow-up AND yields provable zero-shot value suboptimality controlled by κ(d) and linear reward approximation error—or is there an impossibility trade-off between asymmetric quasimetric fidelity and linear zero-shot prompting?

## What the evidence establishes

- **Wang et al. · Jul 2023** · [Section 3.1, Theorems 1–3, pp. 3–4, p. 4](<https://proceedings.mlr.press/v202/wang23al/wang23al.pdf#page=4>) — Handles directed MDP asymmetry via quasimetric embeddings for goal-reaching tasks, without providing a dual inner-product prompting mechanism for general dense rewards.
- **Park et al. · 13 Oct 2023** · [Section 4, p. 4, and Limitations, p. 10, p. 4](<https://arxiv.org/pdf/2310.08887v1#page=4>) — Learns temporal-distance skill representations constrained by symmetric 1-Lipschitz Euclidean norms ‖φ(s') − φ(s)‖_2 ≤ 1, inheriting the same symmetry barrier in directed MDPs.
- **Park et al. · 26 May 2024** · [Sections 4.1–4.2, Equations (3)–(7), pp. 4–5, and Appendix A, p. 14, p. 14](<https://arxiv.org/pdf/2402.15567v2#page=14>) — Introduces Hilbert Foundation Policies for zero-shot RL and explicitly identifies unifying universal quasimetric distances with Hilbert inner-product prompting as an open limitation.

Symmetric Hilbert or Euclidean embeddings whose distortion scales with the asymmetry ratio α(M), or goal-reaching-only quasimetric critics that cannot prompt arbitrary dense rewards r in R zero-shot, do not resolve the problem.

## Source

Seohong Park, Tobias Kreiman, Sergey Levine · [Foundation Policies with Hilbert Representations](<https://arxiv.org/pdf/2402.15567v2#page=14>) · arXiv 2402.15567v2 · Sections 4.1–4.2, Equations (3)–(7), pp. 4–5, and Appendix A, p. 14.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-744) · [All questions](../../../README.md)
