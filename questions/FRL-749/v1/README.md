# Does Test-Time Training admit an unconditional separation from global learning, an optimal adaptive compute–capacity scaling law, and multi-step multilayer softmax Transformer guarantees?

FRL-749 · Revision 1 · Open question · Adapted from the formulation of 29 Sept 2025 · [FrontierRL](https://frontierrltheory.com/questions/frl-749.html)

Learning theory › Test-Time Training separation and scaling laws · Sparse locally linear representations and multilayer Transformers under TTT · Global-vs-local sample complexity and compute–capacity risk frontier

Under the low-degree polynomial conjecture, local Test-Time Training beats global learners by a superpolynomial sample gap on sparse locally linear functions, while single-step linear-attention TTT exhibits exact asymptotic phase transitions. Removing the low-degree assumption, deriving optimal adaptive compute–capacity scaling laws (including test-time online RL), and handling multi-step multilayer softmax Transformers remain open.

## Formulation

Under the Linear Representation Hypothesis on standard Gaussian space (ℝ^d, γ_d), let F_{d,s,k} be the class of s-sparse k-locally linear functions f*(x) = ∑_{i=1}^k (w_i^T x) 1_{K_i}(x) with k ≍ d^{c_1}, s ≍ 1, and bounded L^1 gradient norm. Given a globally underparameterized feature map Ψ : X → ℝ^{d_2}, Test-Time Training specializes on a retrieved neighborhood B_{x*}^Ψ(r) of size k(x*) with test-time gradient budget B_TTT (or runs T gradient steps on a multilayer softmax Transformer with k demonstrations and n in-context examples).

$$
n_{\mathrm{global}}\gtrsim \exp\bigl(\Omega((\log d)^2)\bigr)\gg \mathrm{poly}(d)=n_{\mathrm{TTT}},\qquad \min_{d_2,k(\cdot),B_{\mathrm{TTT}}}\mathbb{E}_{x^*}[\mathcal{R}_{\mathrm{TTT}}(x^*;d_2,k(x^*),B_{\mathrm{TTT}})].
$$

First, can the superpolynomial sample separation between global learning and local TTT on F_{d,s,k} be established unconditionally (beyond SQ/low-degree frameworks)? Second, what is the exact test-point-dependent optimal neighborhood size k*(x*) and joint pretraining-capacity versus test-time-compute frontier (d_2, B_TTT), including interactive test-time online RL? Third, do sharp finite-sample risk bounds and phase transitions extend from single-step one-layer linear attention to multi-step TTT on multilayer softmax Transformers?

## What the evidence establishes

- **Hübotter et al. · 8 Feb 2025** · [Sections 3–4, pp. 4–7, and Section 6, p. 10, p. 10](<https://arxiv.org/pdf/2410.08020v3#page=10>) — Proves nearest-neighbor retrieval redundancy failure for test-time fine-tuning, introduces SIFT active data selection, and flags test-time fine-tuning scaling laws as open.
- **Gozeten et al. · 21 Feb 2026** · [Theorems 4.5 and 5.3, pp. 8–10, and Section 7, p. 13, p. 13](<https://arxiv.org/pdf/2503.11842v2#page=13>) — Derives exact single-step TTT population loss and phase transitions for one-layer linear Transformers, explicitly leaving multi-step TTT and multilayer softmax attention open.
- **Hübotter et al. · 6 Feb 2026** · [Section 6, p. 10, Appendix A.1 Proposition 2, p. 17, and Appendix C.4 Proposition 11, p. 26, p. 10](<https://arxiv.org/pdf/2509.24510v4#page=10>) — Proves SQ/low-degree separation for local TTT on F_{d,s,k} and explicitly poses optimal neighborhood sizing, compute-efficiency tradeoffs, and test-time online RL as open.
- **Wakayama · 19 Oct 2026** · [Section 6, p. 18, p. 18](<https://arxiv.org/pdf/2606.15569v2#page=18>) — Develops PAC-Bayes and Bayes-optimal subspace bounds for kernel-regime linear-Gaussian TTT, leaving non-quadratic losses and deep feature-learning dynamics open.

Low-degree or SQ conditional separations, single-step linear-attention asymptotics, or kernel-regime linear-Gaussian PAC-Bayes bounds without feature learning do not settle unconditional separations, adaptive compute–capacity scaling laws, or multi-step multilayer softmax TTT.

## Source

Jonas Hübotter, Patrik Wolf, Alexander Shevchenko, Dennis Jüni, Andreas Krause, Gil Kur · [Specialization after Generalization: Towards Understanding Test-Time Training in Foundation Models](<https://arxiv.org/pdf/2509.24510v4#page=10>) · ICLR 2026 · arXiv 2509.24510v4 · Section 6, p. 10, Appendix A.1 Proposition 2, p. 17, and Appendix C.4 Proposition 11, p. 26.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-749) · [All questions](../../../README.md)
