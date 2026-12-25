# Does any O(D^2)-memory quadratic weighting scheme prevent forgetting in continual linear classification, and what is the exact implicit bias of early-stopped continual gradient flow?

FRL-811 · Revision 1 · Open question · Adapted from the formulation of 6 Jun 2023 · [FrontierRL](https://frontierrltheory.com/questions/frl-811.html)

Learning theory › Weighted regularization and early stopping in CL · Separable multi-sample continual linear classification under quadratic penalties and GF · Zero-forgetting O(D^2) weighting existence and early-stopping implicit bias

In continual linear regression, full Fisher-information quadratic weighting achieves identically zero forgetting with O(D^2) memory and early-stopped gradient descent matches generalized ℓ_2 regularization. In continual linear classification, however, full Fisher weighting fails even in two dimensions and early stopping diverges from Sequential Max-Margin whenever tasks contain two or more samples.

## Formulation

Consider T ≥ 2 jointly separable binary linear classification tasks S_1, …, S_T ⊂ ℝ^D × {−1, +1} with feasible polyhedral cones W_m = {w in ℝ^D : y w^T x ≥ 1 for all (x, y) in S_m} and nonempty joint cone W* = ⋂_m W_m. Under weak weighted quadratic regularization with positive-definite matrices B_t ≻ 0, iterates align in direction with Weighted Sequential Max-Margin w_t = P_t^(B_t)(w_{t−1}) = argmin_{w in W_t} (w − w_{t−1})^T B_t (w − w_{t−1}) from w_0 = 0. Separately, unregularized continual gradient flow on exponential loss stops at L_t(w_t^(ε)) = ε before advancing to task t + 1.

$$
\exists\, B_t\in\mathbb{S}_{++}^D\ \text{s.t.}\ \mathcal{P}_t^{(B_t)}(w_{t-1})\in\bigcap_{i=1}^t\mathcal{W}_i,\qquad \lim_{\varepsilon\downarrow 0}\frac{w_t^{(\varepsilon)}}{\|w_t^{(\varepsilon)}\|}\ \text{vs.}\ w_t^{\mathrm{SMM}}\ (|S_t|\ge 2).
$$

First, does there exist any online quadratic weighting rule B_t in S_{++}^D maintained with O(D^2) memory (without storing raw past datasets) that guarantees zero forgetting across all jointly separable linear classification task sequences, or is an impossibility lower bound unavoidable for inequality-constrained tasks? Second, for multi-sample tasks (|S_t| ≥ 2), what is the exact limiting direction and quantitative forgetting gap of unregularized early-stopped continual gradient flow on exponential or logistic loss relative to weak explicit regularization?

## What the evidence establishes

- **Evron et al. · 6 Jun 2023** · [Section 5.2, Proposition 5.5 and Figure 5, p. 8, and Section 7.1–7.2, Figure 6, p. 9, p. 8](<https://arxiv.org/pdf/2306.03534v1#page=8>) — Proves Fisher weighting yields zero forgetting in continual linear regression yet reverts to isotropic ℓ_2 and forgets in 2D classification, and proves early stopping diverges from Sequential Max-Margin when |S_t| ≥ 2, posing both questions as open.
- **Zhao et al. · 10 Jun 2024** · [Theorems 4.2 and 5.1, pp. 5 and 7, and Section 6, p. 9, p. 7](<https://arxiv.org/pdf/2406.06213v1#page=7>) — Establishes exact equivalence between matrix-learning-rate early stopping and generalized ℓ_2 regularization strictly for continual linear regression, explicitly leaving separable exponential/logistic classification open.
- **Levinstein et al. · 24 Oct 2025** · [Section 3, p. 4, and Section 6, pp. 9–10, p. 4](<https://arxiv.org/pdf/2506.06501v2#page=4>) — Reduces explicit isotropic regularization and finite-step early stopping to incremental gradient descent in continual linear regression while noting that classification exhibits qualitatively different behavior.
- **Schliserman et al. · 29 Jun 2026** · [Theorem 1, p. 5, p. 5](<https://arxiv.org/pdf/2606.30559v1#page=5>) — Extends the weak-regularization directional alignment characterization to homogeneous deep networks without resolving weighted B_t zero-forgetting schemes or early-stopping implicit bias in linear classification.

Zero-forgetting Fisher or null-space weighting theorems for continual linear regression, early-stopping equivalences restricted to squared-loss regression or single-sample classification tasks (|S_t| = 1), or asymptotic cyclic-ordering convergence bounds do not resolve multi-sample continual linear classification.

## Source

Itay Evron, Edward Moroshko, Gon Buzaglo, Maroun Khriesh, Badea Marjieh, Nathan Srebro, Daniel Soudry · [Continual Learning in Linear Classification on Separable Data](<https://arxiv.org/pdf/2306.03534v1#page=8>) · ICML 2023 · arXiv 2306.03534v1 · Section 5.2, Theorem 5.4, Proposition 5.5 and Figure 5, p. 8, and Section 7.1–7.2, Figure 6, p. 9.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-811) · [All questions](../../../README.md)
