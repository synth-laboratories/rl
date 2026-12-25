# What is the assumption-free minimax regret for heavy-tailed bandits with unknown moment parameters?

FRL-613 · Revision 1 · Open question · Adapted from the formulation of Jul 2025 · [FrontierRL](https://frontierrltheory.com/questions/frl-613.html)

Exploration › Heavy-tailed bandits · Unknown moment parameters · Parameter-free minimax regret

When heavy-tailed bandit arms satisfy 𝔼[|X|^(1+ε)] ≤ u with known (ε,u), minimax regret is Θ(K^(ε/(1+ε)) u^(1/(1+ε)) T^(1/(1+ε))). When (ε,u) are completely unknown and no extra assumptions hold, is the Ω(T^((1+ε)/(1+2ε))) lower bound achievable?

## Formulation

Consider a K-armed stochastic bandit over T rounds where each arm i has unknown reward distribution νᵢ with finite (1+ε)-th raw absolute moment 𝔼_{X~νᵢ}[|X|^(1+ε)] ≤ u for some unknown ε in (0,1] and unknown u ≥ 1. The learner knows only K (and optionally T) and receives no prior bounds on ε, u, or reward support.

$$
\Omega\!\left(T^{(1+\varepsilon)/(1+2\varepsilon)}\right) \le \inf_{\mathcal{A}}\sup_{\varepsilon,u}\frac{R_T(\mathcal{A};\varepsilon,u)}{C(K,u,\varepsilon)} \le \widetilde{O}\!\left(T^{(1+\varepsilon)/(1+2\varepsilon)}\right).
$$

Determine the sharp minimax regret rate achievable without knowing (ε,u) and without extra distributional assumptions (such as bounded means or symmetry), and in particular whether the known Ω(T^((1+ε)/(1+2ε))) lower bound is achievable uniformly over all ε in (0,1] and u ≥ 1.

## What the evidence establishes

- **Bubeck et al. · 8 Sept 2012** · [Theorems 1–2, pp. 3–6, p. 3](<https://arxiv.org/pdf/1209.1727v1#page=3>) — Establishes the minimax rate Θ(T^(1/(1+ε))) for heavy-tailed bandits when the moment order ε and bound u are known in advance.
- **Genalti & Metelli · Jul 2025** · [Section 2, Open Questions 1–3, pp. 2–4, p. 2](<https://raw.githubusercontent.com/mlresearch/v291/main/assets/genalti25a/genalti25a.pdf#page=2>) — Reviews the Ω(T^((1+ε)/(1+2ε))) adaptation barrier for unknown (ε,u) and poses determining the exact assumption-free minimax rate as a COLT open problem.

Algorithms assuming a known lower bound positive ε_min, known moment upper bound u, or bounded reward means are excluded. The question asks for fully parameter-free adaptation over all (ε,u) in (0,1]×[1,∞).

## Source

Gianmarco Genalti, Alberto Maria Metelli · [Open Problem: Regret Minimization in Heavy-Tailed Bandits with Unknown Distributional Parameters](<https://raw.githubusercontent.com/mlresearch/v291/main/assets/genalti25a/genalti25a.pdf#page=2>) · COLT 2025 · PMLR 291 · Section 2, Open Question 1, p. 2.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-613) · [All questions](../../../README.md)
