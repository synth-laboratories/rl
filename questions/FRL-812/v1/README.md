# What are the necessary and sufficient task-subspace geometric conditions for sample replay to reduce rather than increase forgetting in continual linear regression?

FRL-812 · Revision 1 · Open question · Adapted from the formulation of 4 Jun 2025 · [FrontierRL](https://frontierrltheory.com/questions/frl-812.html)

Learning theory › Benign versus harmful continual sample replay · Overparameterized noiseless continual linear regression with episodic replay budget m · Necessary and sufficient principal-angle conditions and minimax replay frontier

Even in noiseless, jointly realizable overparameterized continual linear regression, replaying a single past example or Ω(d) uniformly random samples can strictly increase forgetting. While a minimum principal angle of at least π/4 guarantees benign replay for two tasks, sharp necessary and sufficient geometric conditions and minimax-optimal small-buffer coreset rules remain open.

## Formulation

Consider T noiseless jointly realizable overparameterized linear regression tasks {(X_t, y_t)} with X_t in ℝ^{n_t × d}, rank(X_t) = k_t strictly less than d, and y_t = X_t w*. Let Π_t = X_t^+ X_t and P_t = I − Π_t project onto row(X_t) and ker(X_t). Sequential minimum-norm interpolation satisfies w_T − w* = P_T ⋯ P_1 (−w*) with forgetting F(w_T) = (T − 1)^(−1) Σ_{t=1}^{T−1} ‖X_t(w_T − w*)‖_2^2. Under episodic replay of size m strictly less than d, replaying past samples (X_mem, y_mem) shrinks P_t to P̃_t = I − Π_{span(X_t, X_mem)} and yields iterate w̃_T.

$$
\mathbb{E}[F(\tilde{w}_T)]\le\mathbb{E}[F(w_T)]\ \forall m<d,\qquad (T=2,\ w^*\sim\mathcal{N}(0,I):\ \|P_2 P_1\|_{\mathrm{op}}\le\tfrac{\sqrt{2}}{2}\implies\text{benign}).
$$

What are the necessary and sufficient spectral conditions on the task null-space projectors {P_t}_{t=1}^T (principal angles across T = 2 when ‖P_2 P_1‖_op exceeds √2/2, and across general T ≥ 3 task sequences) and online sample-selection rules R_m under which episodic replay of size m strictly below d is guaranteed never to increase expected forgetting? Furthermore, what is the minimax-optimal forgetting frontier as a function of replay budget m?

## What the evidence establishes

- **Evron et al. · Jul 2022** · [Theorem 6 and Claim 19, pp. 7–10, p. 10](<https://proceedings.mlr.press/v178/evron22a/evron22a.pdf#page=10>) — Characterizes zero-forgetting conditions for two linear regression tasks without replay and reveals that forgetting varies non-monotonically with principal angles between task subspaces, peaking at π/4.
- **Peng & Vidal · 24 Apr 2025** · [Section III and Figure 2, pp. 8–11, p. 10](<https://arxiv.org/pdf/2504.17963v1#page=10>) — Synthesizes orthogonal-projection and adaptive-filtering dynamics for continual linear regression, showing how full-rank subspace storage eliminates forgetting without solving small-buffer sample replay.
- **Mahdaviyeh et al. · 4 Jun 2025** · [Theorems 3.2 and 3.5, pp. 4–5, Proposition 3.6, pp. 5–6, and Section 6, p. 9, p. 6](<https://arxiv.org/pdf/2506.04377v1#page=6>) — Proves worst-case single-sample and average-case Ω(d)-random-sample replay can strictly increase forgetting, establishes the ‖P_2 P_1‖_op ≤ √2/2 sufficient condition for T = 2, and explicitly poses necessary and sufficient geometric conditions as open.

Full-rank recovery when m ≥ d, O(d^2) null-space projector storage, monotonic replay results specialized to i.i.d. isotropic Gaussian tasks without subspace alignment, or sufficient-only T = 2 bounds under ‖P_2 P_1‖_op ≤ √2/2 do not characterize the sharp benign-versus-harmful replay boundary.

## Source

Yasaman Mahdaviyeh, James Lucas, Mengye Ren, Andreas S. Tolias, Richard Zemel, Toniann Pitassi · [Replay Can Provably Increase Forgetting](<https://arxiv.org/pdf/2506.04377v1#page=6>) · CoLLAs 2025 · arXiv 2506.04377v1 · Theorems 3.2 and 3.5, pp. 4–5, Proposition 3.6, pp. 5–6, and Section 6, p. 9, p. 6.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-812) · [All questions](../../../README.md)
