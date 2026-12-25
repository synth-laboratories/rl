# Do asymptotically good constant-alphabet tree codes admit an unconditional explicit polynomial-time construction?

FRL-664 · Revision 1 · Open question · Adapted from the formulation of 27 Aug 2013 · [FrontierRL](https://frontierrltheory.com/questions/frl-664.html)

Partial observability › Networked control and coding · Causal constant-alphabet tree codes · Explicit polynomial-time construction

Random tree codes exist over constant alphabets and provide the causal anytime reliability required to stabilize unstable linear plants over noisy links, yet every unconditional explicit construction still pays a growing alphabet size. Can an unconditional polynomial-time construction achieve constant alphabet and constant relative distance simultaneously?

## Formulation

Fix constants d ≥ 2 and relative distance α in (0, 1). A d-ary tree code of depth n over finite output alphabet Σ is a labeling T mapping every nonempty path u in {0, …, d−1}^ℓ (1 ≤ ℓ ≤ n) to a symbol T(u) in Σ such that for any two distinct full paths u, v of length n whose lowest common ancestor has depth k (0 ≤ k ≤ n−1), their suffix labelings differ in at least α(n−k) of the remaining n−k positions. An explicit polynomial-time family computes T(u) deterministically in poly(n) time given (n, u) with alphabet size |Σ| = O_{d,α}(1) independent of n.

$$
\Delta_{\mathrm{Ham}}\!\Bigl(\bigl(T(u_{\le t})\bigr)_{t=k+1}^{n},\,\bigl(T(v_{\le t})\bigr)_{t=k+1}^{n}\Bigr)\ge\alpha(n-k),\qquad |\Sigma|=O_{d,\alpha}(1).
$$

Does there exist an unconditional deterministic polynomial-time algorithm that, for fixed constants d ≥ 2 and α in (0, 1) and every depth n, computes the labels T(u) of an asymptotically good d-ary tree code with constant alphabet size |Σ| = O_{d,α}(1) and constant relative distance α? Equivalently in networked control, can such an explicit constant-alphabet causal code achieve positive anytime reliability for stabilizing an unstable linear plant over a noisy link?

## What the evidence establishes

- **Sahai & Mitter · 4 Jan 2006** · [Sections II–III, Theorem 3.3, pp. 7–11, p. 8](<https://arxiv.org/pdf/cs/0601007v1#page=8>) — Proves that anytime capacity is necessary and sufficient for stabilizing an unstable scalar linear system over a noisy channel and establishes random infinite tree-code achievability.
- **Sahai & Mitter · 25 Oct 2006** · [Section III, Theorems 3.1–3.2, p. 10, p. 10](<https://arxiv.org/pdf/cs/0610146v1#page=10>) — Extends the necessity and sufficiency of anytime rate regions and causal tree-code reliability from scalar plants to unstable vector linear dynamical systems.
- **Moore & Schulman · 27 Aug 2013** · [Section 1, p. 2, and Sections 3–4, Conjectures 1 and 3, pp. 4–6, p. 4](<https://arxiv.org/pdf/1308.6007v1#page=4>) — Constructs an explicit constant-alphabet tree code conditional on an unproven exponential-sum conjecture and notes that unconditional explicit asymptotically good tree codes remain open.
- **Narayanan & Weidner · 16 Sept 2019** · [Section 1, pp. 1–2, and Theorems 1.1–1.2, p. 4, p. 2](<https://arxiv.org/pdf/1909.07413v1#page=2>) — Develops Las Vegas polynomial-time decoding for polylogarithmic-alphabet Cohen–Haeupler–Schulman tree codes while emphasizing that unconditional constant-alphabet explicit tree codes remain open.

Probabilistic existence proofs, constructions whose alphabet size grows with n (such as polylogarithmic in n), and constructions conditional on unproven number-theoretic conjectures such as Moore–Schulman exponential-sum bounds or the ABC conjecture do not settle the question.

## Source

Cristopher Moore, Leonard J. Schulman · [Tree Codes and a Conjecture on Exponential Sums](<https://arxiv.org/pdf/1308.6007v1#page=2>) · arXiv 1308.6007v1 · Section 1, p. 2, and Section 4, Conjectures 1 and 3, pp. 4–6.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-664) · [All questions](../../../README.md)
