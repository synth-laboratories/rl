# Which parallel-trainable sequence architectures simultaneously achieve exact state tracking and polynomial online exploration in NC^1-complete non-mixing POMDPs?

FRL-788 · Revision 1 · Open question · Adapted from the formulation of 27 May 2024 · [FrontierRL](https://frontierrltheory.com/questions/frl-788.html)

Partial observability › Parallelizable POMDP state tracking and exploration · Regular-language non-mixing POMDPs including NC^1-complete monoids · Zero-error length extrapolation and polynomial online exploration regret

Constant-depth log-precision Transformers cannot solve NC^1-complete regular-language POMDPs under TC^0 ≠ NC^1 and fail length extrapolation on sensitive regular languages, while diagonal linear recurrences inherit the same TC^0 ceiling and nonlinear RNNs lack parallel scan training. A parallel-trainable architecture combining exact state tracking with provable online exploration remains open.

## Formulation

For any regular language L ⊆ Σ* recognized by a minimal deterministic finite automaton (Q, Σ, δ, q_0, F), define the non-mixing POMDP M_L (and horizon-n truncation M_L(n)) with latent state (q_t, w_t), emitted observation w_t in Σ ∪ {#}, and terminal reward for exact acceptance at #. Consider constant-depth poly(|Q|)-width sequence architectures A trainable via parallel scan or attention, evaluated both on zero-error length extrapolation sup_{n ≥ 1} (V*_{M_L(n)} − V^{π_A}_{M_L(n)}) = 0 and on K-episode online exploration regret.

$$
\sup_{n\ge 1}\bigl(V^*_{M_L(n)}-V^{\pi_{\mathcal{A}}}_{M_L(n)}\bigr)=0\quad\wedge\quad\mathrm{Reg}_{\mathcal{A}}(K;M_L)=\widetilde{O}\bigl(\mathrm{poly}(|Q|,|\Sigma|,H)\sqrt{K}\bigr)\quad\forall L\in\mathrm{REG}.
$$

Identify a parallel-trainable sequence architecture (such as non-diagonal, input-dependent, or hybrid recurrent–attention models) that simultaneously achieves (1) exact length-extrapolating belief and automaton state tracking across all regular-language non-mixing POMDPs including NC^1-complete monoids like S_5, and (2) provably polynomial-sample online active exploration regret beyond exploitation-only guarantees.

## What the evidence establishes

- **Merrill & Sabharwal · 11 Oct 2023** · [Sections 3–4, pp. 4–7, p. 5](<https://arxiv.org/pdf/2310.07923v1#page=5>) — Establishes TC^0 circuit ceilings for constant-depth log-precision Transformers without long chain-of-thought steps, underpinning the finite-state tracking barrier.
- **Ni et al. · 3 Nov 2023** · [Sections 3–4, pp. 4–8, p. 6](<https://arxiv.org/pdf/2307.03864v4#page=6>) — Decouples retrieval memory from long-horizon credit assignment in Transformer RL without resolving regular-language state tracking or active POMDP exploration.
- **Lu et al. · 30 May 2024** · [Theorems 4.4 and 4.6, pp. 4–5, and Section 7, p. 9, p. 5](<https://arxiv.org/pdf/2405.17358v3#page=5>) — Proves constant-depth log-precision Transformers fail NC^1-complete POMDPs and length extrapolation, notes linear recurrent units lack regular-language guarantees, and explicitly leaves online exploration analysis open.
- **Zhao et al. · Jul 2026** · [Sections 3–5, pp. 4–11, p. 4](<https://raw.githubusercontent.com/mlresearch/v306/main/assets/zhao26j/zhao26j.pdf#page=4>) — Analyzes why linear recurrent memory suffices in structured partially observable RL settings, without overcoming the TC^0 ceiling for non-solvable NC^1 state-tracking monoids or proving online exploration regret.

Unparallelizable nonlinear RNNs and LSTMs that suffer empirical long-horizon memory decay, diagonal linear SSMs and LRUs confined to TC^0 on non-solvable monoids, supervised formal-language expressivity proofs without RL exploration, or exploitation-only POMDP analyses do not resolve the joint architecture and exploration problem.

## Source

Chenhao Lu, Ruizhe Shi, Yuyao Liu, Kaizhe Hu, Simon S. Du, Huazhe Xu · [Rethinking Transformers in Solving POMDPs](<https://arxiv.org/pdf/2405.17358v3#page=9>) · ICML 2024 · arXiv 2405.17358v3 · Section 7, p. 9, Theorem 4.4, p. 4, and Theorem 4.6, p. 5.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-788) · [All questions](../../../README.md)
