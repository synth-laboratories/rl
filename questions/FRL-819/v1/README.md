# Under SETH, does dynamic ε-value maintenance under local updates in linear or function-approximation MDPs require near-linear-in-d amortized update time?

FRL-819 · Revision 1 · Conjecture · Adapted from the formulation of 13 Jul 2023 · [FrontierRL](https://frontierrltheory.com/questions/frl-819.html)

Planning › Fine-grained complexity of non-stationary RL · Dynamic ε-value maintenance under elementary local edits in linear/FA MDPs · SETH-conditional amortized update time Ω((dH)^(1 − o(1))) versus sublinear-in-d

In tabular non-stationary MDPs undergoing elementary single-entry edits, no dynamic algorithm can beat (SAH)^(1 − o(1)) amortized update time under the Strong Exponential Time Hypothesis—effectively forcing full re-planning. Papadimitriou and Peng conjecture that an analogous fine-grained lower bound persists under linear and general function approximation.

## Formulation

Consider a finite-horizon non-stationary MDP undergoing a sequence of T elementary local updates, where each round t modifies one local transition or reward parameter and the algorithm must maintain an ε-accurate optimal initial value |V_t − V_{t,1}*(s_init)| ≤ ε (or ε-optimal policy). While tabular general edits require (SAH)^(1 − o(1)) amortized time under SETH (whereas action insertions alone take Õ(H^5 / ε^3)), extend this dynamic maintenance model to d-dimensional linear MDPs P_{t,h}(s'|s,a) = φ(s,a)^T μ_{t,h}(s'), r_{t,h}(s,a) = φ(s,a)^T θ_{t,h} or general function-approximation MDPs with representation complexity d under elementary parameter updates.

$$
\mathrm{SETH}\implies\mathrm{Amortized\ update\ time\ per\ local\ FA\ MDP\ edit}\ge\Omega\bigl((dH)^{1-o(1)}\bigr)\quad\text{vs.}\ \widetilde{O}\bigl(\mathrm{poly}(H,\varepsilon^{-1})\bigr).
$$

Under SETH (or related fine-grained complexity hypotheses), does dynamic ε-value maintenance under elementary local edits in d-dimensional linear MDPs, linear mixture MDPs, or general function-approximation MDPs require amortized update time Ω((dH)^(1 − o(1))) (or poly(d)^(1 − o(1))), or does low-rank linear algebraic structure permit genuinely sublinear-in-d incremental value updates via dynamic matrix sketching?

## What the evidence establishes

- **Papadimitriou & Peng · 13 Jul 2023** · [Theorem 3.1, p. 5, Theorems 4.1–4.2, p. 11, and Section 5, p. 12, p. 12](<https://arxiv.org/pdf/2307.06877v1#page=12>) — Proves the (SAH)^(1 − o(1)) SETH lower bound for tabular local MDP edits via Bichromatic Max-IP, proves Õ(H^5/ε^3) update time for incremental action insertions, and explicitly conjectures a similar negative result under function approximation.
- **Wei & Luo · 5 Sept 2021** · [Table 1, p. 2, and Section 3, p. 5, p. 5](<https://arxiv.org/pdf/2102.05406v3#page=5>) — Achieves parameter-free statistical dynamic regret in non-stationary linear MDPs via periodic black-box restarts that re-solve from scratch rather than maintaining values incrementally.
- **Li et al. · 5 Nov 2024** · [Section 4.2.1, p. 8, and Section 6, p. 10, p. 10](<https://arxiv.org/pdf/2411.03107v1#page=10>) — Establishes minimax statistical dynamic regret in non-stationary linear mixture MDPs with full per-episode planning updates, highlighting the absence of sublinear-in-d dynamic maintenance algorithms.

Tabular SETH lower bounds scaling with (SAH)^(1 − o(1)), insertion-only Lazy-QVI upper bounds, stationary MDP planning complexity results, or statistical dynamic-regret bounds that allow full per-round re-solving do not settle the fine-grained dynamic update complexity of linear or function-approximation MDPs.

## Source

Christos Papadimitriou, Binghui Peng · [The complexity of non-stationary reinforcement learning](<https://arxiv.org/pdf/2307.06877v1#page=12>) · ALT 2024 · arXiv 2307.06877v1 · Theorem 3.1, p. 5, Theorems 4.1–4.2, p. 11, and Section 5, Discussion, p. 12.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-819) · [All questions](../../../README.md)
