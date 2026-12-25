# Under what spectral and initiation-set conditions do global-initiation eigenoptions reduce the ε-greedy random-walk covering length to polynomial while point-initiation covering options fail?

FRL-785 · Revision 1 · Conjecture · Adapted from the formulation of 12 Oct 2021 · [FrontierRL](https://frontierrltheory.com/questions/frl-785.html)

Successor representations › Eigenoptions versus covering options under ε-greedy random-walk covering length · Tabular MDPs with off-policy ε-greedy Q-learning and temporally extended options · Polynomial Liu–Brunskill covering length L(M, O_eig^(k)) and initiation-set separation

Empirically, augmenting off-policy ε-greedy Q-learning with just a handful of global-initiation eigenoptions derived from the Successor Representation dramatically accelerates learning across hard-exploration tabular MDPs, whereas point-initiation covering options fail to help. Machado, Barreto, Precup, and Bowling conjectured that global-initiation eigenoptions transform exponential random-walk covering lengths into polynomial ones under the Liu–Brunskill PAC criterion.

## Formulation

Consider a tabular MDP M = (S, A, P, R, γ) in which an agent learns primitive action-values Q(s, a) off-policy while performing temporally extended ε-greedy exploration with k precomputed options O = {o_1, …, o_k} (without enlarging the high-level value space). Let O_eig^(k) be the top-k eigenoptions from the Successor Representation or graph Laplacian (each with global initiation set I_o = S), and let O_cov^(k) be the top-k point-initiation covering options (|I_o| = 1). Let L(M, O) := inf{t in ℕ : ∀(s, a), P_{π_unif(A ∪ O)}[τ_{(s,a)} ≤ t] ≥ 1/2} denote the Liu–Brunskill covering length governing polynomial PAC sample complexity of simple ε-greedy exploration.

$$
L\bigl(M,\mathcal{O}_{\mathrm{eig}}^{(k)}\bigr)=\mathrm{poly}(S,A)\ll L(M,\emptyset)=2^{\Omega(S)}\quad\text{for }k=O(\mathrm{polylog}\,S),\quad\text{while }\mathcal{O}_{\mathrm{cov}}^{(k)}\text{ fails.}
$$

Prove or characterize the exact MDP classes and spectral/initiation-set conditions under which k = O(polylog S) broad-initiation eigenoptions collapse an exponentially large primitive covering length L(M, ∅) = 2^(Ω(S)) to polynomial L(M, O_eig^(k)) = poly(S, A) for off-policy ε-greedy Q-learning, and formally explain the separation between global-initiation eigenoptions and sparse-initiation covering options under online ε-greedy sampling.

## What the evidence establishes

- **Machado et al. · Feb 2023** · [Section 6.2, pp. 19–20, p. 19](<https://jmlr.org/papers/volume24/21-1213/21-1213.pdf#page=19>) — Empirically demonstrates that four global-initiation eigenoptions accelerate ε-greedy Q-learning while covering options do not, and explicitly conjectures the Liu–Brunskill random-walk covering-length transformation and initiation-set separation.
- **Jinnai et al. · Jun 2019** · [Section 4, Theorem 2, p. 4, p. 4](<https://proceedings.mlr.press/v97/jinnai19b/jinnai19b.pdf#page=4>) — Proves worst-case cover-time upper bounds for point-initiation covering options under uniform random walks without establishing the ε-greedy PAC covering-length separation against broad-initiation eigenoptions.
- **Klissarov et al. · 9 Sept 2026** · [Section 4.9.1, p. 64, p. 64](<https://arxiv.org/pdf/2506.14045v2#page=64>) — Reviews spectral and cover-time option discovery methods and highlights open theoretical gaps linking initiation-set structure to online exploration sample complexity.

Separate questions on how many eigenoptions suffice to place every state in some option's termination set, NP-hardness of computing cover-time-minimizing point shortcuts, or single-shortcut cover-time non-monotonicity do not settle the off-policy ε-greedy covering-length conjecture and initiation-set separation.

## Source

Marlos C. Machado, André Barreto, Doina Precup, Michael Bowling · [Temporal Abstraction in Reinforcement Learning with the Successor Representation](<https://jmlr.org/papers/volume24/21-1213/21-1213.pdf#page=19>) · JMLR 24(80), 2023 · Section 6.2, pp. 19–20.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-785) · [All questions](../../../README.md)
