# Does single-site Glauber dynamics for uniform proper q-colorings mix rapidly on every bounded-degree graph whenever q ≥ Δ + 2?

FRL-680 · Revision 1 · Conjecture · Adapted from the formulation of 5 Jul 2024 · [FrontierRL](https://frontierrltheory.com/questions/frl-680.html)

Markov chains › MCMC sampling · Proper graph colorings · Glauber mixing threshold

After 25 years at Vigoda's (11/6)Δ threshold, Carlson and Vigoda pushed general-graph rapid mixing for uniform proper q-colorings down to q ≥ 1.809Δ. Reaching the ergodicity threshold q ≥ Δ + 2—or even breaking the triangle-free barrier α*Δ ≈ 1.763Δ on general graphs—remains open.

## Formulation

Let G = (V, E) be an arbitrary n-vertex undirected graph of maximum degree Δ ≥ 3, and let Ω_q(G) be the set of proper q-colorings σ : V → {1, …, q} with σ(u) ≠ σ(v) for all {u, v} in E. At each step, the single-site heat-bath Glauber dynamics picks a uniform vertex v in V and resamples σ(v) uniformly from the colors unused by its neighbors N_G(v), converging to the uniform distribution μ_G on Ω_q(G) whenever q ≥ Δ + 2.

$$
q\ge \Delta+2\ \Longrightarrow\ t_{\mathrm{mix}}^{\mathrm{Glauber}}\bigl(\Omega_q(G)\bigr)=O_{\Delta}(n\log n)\quad \text{for all }G\text{ with }\Delta(G)\le \Delta.
$$

Does the single-site Glauber dynamics for proper q-colorings mix in polynomial time—and optimally in O_Δ(n log n) steps—on every n-vertex graph of maximum degree Δ whenever q ≥ Δ + 2? Even breaking the triangle-free threshold α*Δ ≈ 1.763Δ or reaching (1 + ε)Δ for arbitrary ε strictly above 0 on general graphs with triangles remains open.

## What the evidence establishes

- **Anari et al. · 2 Jan 2020** · [Section 1, Theorems 1.1–1.3, pp. 2–3, and Section 6, p. 23, p. 2](<https://arxiv.org/pdf/2001.00303v1#page=2>) — Introduces spectral independence in high-dimensional expanders to prove rapid mixing of Glauber dynamics throughout tree uniqueness for the 2-spin hardcore model.
- **Chen et al. · 16 Jul 2020** · [Section 1, Theorem 1, pp. 2–3, p. 3](<https://arxiv.org/pdf/2007.08058v1#page=3>) — Applies spectral independence to graph colorings, proving rapid mixing for q ≥ α*Δ + 1 (α* ≈ 1.763) on triangle-free graphs of bounded degree.
- **Carlson & Vigoda · 5 Jul 2024** · [Section 1, Theorem 1.1, p. 3, and Section 6, Conclusions, p. 25, p. 25](<https://arxiv.org/pdf/2407.04870v1#page=25>) — Breaks Vigoda's 25-year (11/6)Δ general-graph barrier via flip dynamics with a simple metric down to q ≥ 1.809Δ (Δ ≥ 125), stating improvement below 1.8Δ and toward Δ + 2 on general graphs as the major open question.

Rapid-mixing bounds requiring girth conditions, triangle-freeness, large maximum degree only above 1.809Δ, or non-Markovian approximate counting algorithms do not settle general-graph Glauber mixing down to Δ + 2.

## Source

Charlie Carlson, Eric Vigoda · [Flip Dynamics for Sampling Colorings: Improving (11/6 − ε) Using a Simple Metric](<https://arxiv.org/pdf/2407.04870v1#page=25>) · arXiv 2407.04870v1 · Section 1, Theorem 1.1, p. 3, and Section 6, Conclusions, p. 25.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-680) · [All questions](../../../README.md)
