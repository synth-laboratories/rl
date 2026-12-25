# What is the exact parallel-versus-sequential test-time compute frontier for bounded-depth Transformers and sequential reward-filtered inference?

FRL-803 · Revision 1 · Open question · Adapted from the formulation of 27 May 2025 · [FrontierRL](https://frontierrltheory.com/questions/frl-803.html)

Learning theory › Parallel-versus-sequential test-time compute frontier · Bounded-depth Transformers on graph reasoning and sequential reward-filtered LLM inference · Direct VQM Transformer bounds, optimal (K*, T*) allocation and minimax sequential TTC

Long sequential chains of thought beat exponentially many short parallel chains inside the heuristic Vertex Query Model, and sequential reward filtering beats parallel Best-of-N over mixture-of-reference language models with an extra square-root overhead under margin assumptions. Proving the VQM barrier directly for bounded-depth Transformers, removing the sequential-filtering gap and margin/ORM assumptions, and characterizing optimal parallel–sequential mixes remain open.

## Formulation

Compare parallel versus sequential test-time compute in two regimes: (1) bounded-depth log-precision Transformers on n-vertex graph connectivity comparing K parallel chains of length T_par against one sequential chain of length T_seq under budget K · Cost(T) ≤ B; and (2) sequential interactive inference from a mixture-of-reference LLM π_LLM(· | h) = ∑_τ π_ref^τ(· | x) P_D(τ | h) with reward feedback r(a_i, x), where parallel BoN needs Θ(M_{LLM}^{x, ε}) samples while sequential inference has lower bound M_{τ*(x)}^{x, ε} and RF-SeqBoN upper bound Õ(M_{τ*(x)}^{x, ε} + n̄ √(M_{LLM}^{x, ε} − M_{τ*(x)}^{x, ε})).

$$
M_{\tau^*(x)}^{x,\varepsilon}\le n_{\mathrm{seq}}^*(x,\varepsilon)\le\widetilde{O}\Bigl(M_{\tau^*(x)}^{x,\varepsilon}+\bar{n}\sqrt{M_{\mathrm{LLM}}^{x,\varepsilon}-M_{\tau^*(x)}^{x,\varepsilon}}\Bigr),\quad (K^*(B),T^*(B)).
$$

First, prove or refute that bounded-depth Transformers on graph connectivity are restricted by the Vertex Query Model for super-constant T_par = ω(1), and determine the compute-optimal parallel–sequential allocation (K*(B), T*(B)). Second, close the n̄ √(M_{LLM}^{x, ε} − M_{τ*(x)}^{x, ε}) statistical gap in sequential reward filtering for general (ε, π*) without identifiability-margin assumptions, and characterize sequential filtering under imperfect, hackable outcome reward models.

## What the evidence establishes

- **Setlur et al. · 18 Feb 2025** · [Sections 3–4, pp. 5–10, p. 6](<https://arxiv.org/pdf/2502.12118v2#page=6>) — Separates verifier-based RL from verifier-free test-time scaling without establishing tight parallel-vs-sequential budget allocation or VQM Transformer lower bounds.
- **Mirtaheri et al. · 9 Jan 2026** · [Theorems 1–3, pp. 4–7, Theorem 4, p. 21, and Section 6, p. 13, p. 5](<https://arxiv.org/pdf/2505.21825v2#page=5>) — Proves conditional L ⊈ TC^0 and exponential RVQM parallel-vs-sequential separations, explicitly leaving direct VQM bounds for bounded-depth Transformers and optimal parallel–sequential mixes open.
- **Yu et al. · 4 Dec 2025** · [Theorem 4.3, p. 6, Theorem 5.5 and Remark 5.7, pp. 8–9, and Section 6.1, p. 12, p. 9](<https://arxiv.org/pdf/2512.04558v1#page=9>) — Proves the first statistical separation between parallel BoN and sequential RF-SeqBoN on mixture-of-reference LLMs, explicitly leaving the square-root gap, general (ε, π*), and ORM over-optimization open.
- **Gai et al. · 19 Oct 2026** · [Section 1.1, pp. 2–3, and Appendix A, p. 14, p. 3](<https://arxiv.org/pdf/2610.27157v1#page=3>) — Establishes conditional NL ⊈ TC^0 separations between inference-time search scaffolds and distilled short-CoT students without resolving VQM-for-Transformers or sequential filtering optimality.

Oracle-restricted VQM separations without direct Transformer circuit proofs, constant-length CoT separations under TC^0 assumptions, or small-ε high-margin sequential bounds with exact outcome verifiers do not resolve the parallel–sequential frontier.

## Source

Parsa Mirtaheri, Ezra Edelman, Eran Malach, Samy Jelassi, Enric Boix-Adserà · [Let Me Think! A Long Chain-of-Thought Can Be Worth Exponentially Many Short Ones](<https://arxiv.org/pdf/2505.21825v2#page=13>) · NeurIPS 2025 · arXiv 2505.21825v2 · Section 6, p. 13, and Theorems 1–3, pp. 4–7.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-803) · [All questions](../../../README.md)
