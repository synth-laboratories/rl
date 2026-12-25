# What is the minimax memory–accuracy frontier for improper continual feature extraction with shared nonlinear representations?

FRL-814 · Revision 1 · Open question · Adapted from the formulation of 27 Mar 2022 · [FrontierRL](https://frontierrltheory.com/questions/frl-814.html)

Representation learning › Improper continual nonlinear feature extraction · Sequential k-task learning with shared low-rank nonlinear representations · Minimax improper memory–accuracy frontier M*_imp(H, k, r, d, ε)

In continual feature extraction across k tasks sharing an r-dimensional representation, linear features admit efficient zero-forgetting learning with O(dr + kr) memory, whereas proper nonlinear feature extraction is information-theoretically impossible even for two-layer quadratic CNNs. Whether improper overparameterized representations can break the trivial O(k · size(H)) memory barrier remains open.

## Formulation

A continual learner sequentially observes k task distributions D_1, …, D_k over ℝ^d × ℝ jointly realizable by a shared nonlinear representation R* : ℝ^d → ℝ^r (r much smaller than d, k) from a feature class H and task-specific linear heads v_1*, …, v_k* in ℝ^r, so y = ⟨v_i*, R*(x)⟩ on D_i. After task i, the learner updates its internal state within memory budget M and commits to v_i without revisiting past data or revising earlier heads, targeting E_{D_j}[(⟨v_j, R(x)⟩ − y)^2]/2 ≤ ε for all j ≤ i.

$$
M^*_{\mathrm{imp}}(\mathcal{H},k,r,d,\varepsilon):=\inf\bigl\{M:\max_{1\le j\le k}\mathcal{L}_j\le\varepsilon\ \mathrm{w.p.}\ge\tfrac{2}{3}\bigr\},\qquad M^*_{\mathrm{prop}}(\mathcal{H}_{\mathrm{nonlin}})=\infty.
$$

For natural nonlinear representation classes H (such as two-layer polynomial or ReLU networks where improper learning corresponds to overparameterized width r' exceeding r), what is the sharp minimax memory–accuracy frontier M*_imp(H, k, r, d, ε)? Can sublinear-in-k improper capacity (such as poly(d, r, 1/ε)) suffice under shared low-rank realizability, or is an Ω(k · r) or Ω(k · size(H)) single-pass lower bound unavoidable, and how does the frontier change when task identity is unknown at test time?

## What the evidence establishes

- **Peng & Risteski · 27 Mar 2022** · [Theorems 2.11–2.12, pp. 4–5, and Section 6, p. 12, p. 12](<https://arxiv.org/pdf/2203.14383v1#page=12>) — Introduces the continual feature-extraction formalization, proves DPGrad succeeds for linear features in O(dr + kr) memory, proves proper impossibility for two-layer quadratic CNNs, and explicitly poses improper memory–accuracy trade-offs and unknown task identity as open.
- **Chen et al. · 22 Apr 2022** · [Theorems 1.1–1.3, pp. 3–4, p. 3](<https://arxiv.org/pdf/2204.10830v1#page=3>) — Establishes single-pass Ω(kdb/ε) improper memory lower bounds and an exponential multi-pass proper-versus-improper separation for worst-case PAC classes without shared low-rank nonlinear feature structure.
- **Schliserman et al. · 29 Jun 2026** · [Theorem 5, p. 8, p. 8](<https://arxiv.org/pdf/2606.30559v1#page=8>) — Independently confirms that minimal-capacity two-homogeneous nonlinear models fail to converge globally under sequential weak-regularization projections even without frozen linear heads.

Linear representation algorithms such as DPGrad, proper-learner impossibility proofs restricted to fixed width r, or worst-case PAC memory lower bounds that do not enforce shared low-rank nonlinear realizability y = ⟨v_i*, R*(x)⟩ do not settle the improper continual nonlinear feature-extraction frontier.

## Source

Binghui Peng, Andrej Risteski · [Continual learning: a feature extraction formalization, an efficient algorithm, and fundamental obstructions](<https://arxiv.org/pdf/2203.14383v1#page=12>) · NeurIPS 2022 · arXiv 2203.14383v1 · Definition 2.2, p. 3, Theorems 2.11–2.12, pp. 4–5, Section 5, pp. 11–12, and Section 6, p. 12.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-814) · [All questions](../../../README.md)
