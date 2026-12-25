# Does simple random walk exhibit total-variation cutoff on every sequence of finite vertex-transitive bounded-degree spectral expanders?

FRL-679 · Revision 1 · Conjecture · Adapted from the formulation of 16 Jul 2015 · [FrontierRL](https://frontierrltheory.com/questions/frl-679.html)

Markov chains › Markov chain cutoff · Vertex-transitive bounded-degree expanders · Total-variation cutoff window

Breakthroughs from 2015 through November 2026 proved total-variation cutoff for Ramanujan graphs, non-negatively curved chains, local product-condition chains, random Cayley graphs of all finite groups, and sparse Abelian groups. Whether every deterministic sequence of finite vertex-transitive bounded-degree spectral expanders exhibits cutoff remains open.

## Formulation

Let (G_n)_{n ≥ 1} be a sequence of finite, connected, undirected, vertex-transitive d-regular graphs with diverging size |V(G_n)| → ∞, uniformly bounded degree 3 ≤ d ≤ D, and uniform spectral expansion inf_n (1 − λ_2(P_n)) ≥ c for some constant c strictly above 0, where P_n is the transition matrix of the lazy (or continuous-time) simple random walk on G_n and π_n is uniform on V(G_n). Define the total-variation mixing time t_mix^{(n)}(ε) = min{t ≥ 0 : ‖P_n^t(x, ·) − π_n‖_TV ≤ ε}, which is independent of x by vertex-transitivity.

$$
\inf_{n\ge 1}\bigl(1-\lambda_2(P_n)\bigr)>0\ \Longrightarrow\ \lim_{n\to\infty}\frac{t_{\mathrm{mix}}^{(n)}(\varepsilon)-t_{\mathrm{mix}}^{(n)}(1-\varepsilon)}{t_{\mathrm{mix}}^{(n)}(1/4)}=0\quad \forall\,\varepsilon\in(0,1/2).
$$

Must the lazy or continuous-time simple random walk on every sequence of finite connected vertex-transitive bounded-degree spectral expanders exhibit total-variation cutoff? Equivalently, by Salez's sharp varentropy equivalence on expanders, must the varentropy Var(−log(|V(G_n)| P_n^t(o, X_t))) be o(t^2) along t of order t_mix^{(n)} for every such sequence?

## What the evidence establishes

- **Lubetzky & Peres · 16 Jul 2015** · [Abstract, p. 1, Theorem 1, p. 2, and Section 1, p. 3, p. 2](<https://arxiv.org/pdf/1507.04725v1#page=2>) — Proves total-variation cutoff for simple random walk on every sequence of non-bipartite d-regular Ramanujan graphs while recalling Peres's 2004 conjecture for all vertex-transitive expanders.
- **Salez · 19 Jul 2023** · [Theorems 1–2, pp. 4–5, and Section 2, Conjecture 1, p. 6, p. 6](<https://arxiv.org/pdf/2307.10066v1#page=6>) — Proves that cutoff on bounded-degree expanders is equivalent to o(t_mix^2) varentropy and highlights cutoff on transitive expanders as a central open problem.
- **Pedrotti & Salez · 22 Jan 2025** · [Section 2, Theorem 1, p. 5, p. 5](<https://arxiv.org/pdf/2501.13079v1#page=5>) — Establishes a sharp discrete cutoff criterion for all non-negatively curved Markov chains under the product condition via an approximate chain rule.
- **Pedrotti & Salez · 6 Jul 2026** · [Section 1, Conjecture 1, p. 3, and Section 2, Theorem 1, p. 4, p. 4](<https://arxiv.org/pdf/2607.05345v1#page=4>) — Proves that the mixing window of any Markov process is universally O(1/γ_⋆) in terms of the non-equilibrium local Poincaré constant γ_⋆, repairing Peres's product condition without reversibility.
- **Zhu · 30 Oct 2026** · [Section 1, Conjecture 1.1, p. 1, and Theorems 1.2–1.3, pp. 3–4, p. 3](<https://arxiv.org/pdf/2610.41347v1#page=3>) — Resolves the Aldous–Diaconis conjecture by proving cutoff with high probability for random Cayley graphs of every finite group with logarithmically many random generators.
- **Blachar et al. · 17 Nov 2026** · [Section 1, Theorem 1, p. 3, and Theorem 2, p. 4, p. 3](<https://arxiv.org/pdf/2611.23180v1#page=3>) — Proves equivalence between cutoff and the product condition for all logarithmically sparse Abelian group random walks, leaving deterministic non-Abelian transitive expanders open.

Proofs restricted to Ramanujan graphs, non-negatively curved graphs, random Cayley graphs, Abelian groups, or chains assuming a diverging non-equilibrium local Poincaré product do not settle arbitrary deterministic non-Abelian vertex-transitive expanders.

## Source

Eyal Lubetzky, Yuval Peres · [Cutoff on all Ramanujan graphs](<https://arxiv.org/pdf/1507.04725v1#page=3>) · arXiv 1507.04725v1 · Abstract, p. 1, and Section 1, p. 3.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-679) · [All questions](../../../README.md)
