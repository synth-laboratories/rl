# What is the complexity of minimal multidimensional Markov reward dimension and the tight scalar-Markov approximation regret for MORL and risk-sensitive tasks?

FRL-761 · Revision 1 · Open question · Adapted from the formulation of Jul 2023 · [FrontierRL](https://frontierrltheory.com/questions/frl-761.html)

Planning › Multidimensional Markov reward dimension and scalar approximation regret · Controlled Markov processes with MORL, risk-sensitive and SOAP objectives · Complexity of minimal dimension d* and tight scalar approximation regret

Exact scalar Markov reward expressivity is settled axiomatically, while multi-objective, risk-sensitive, and modal tasks are generally non-Markov-expressible yet representable by multidimensional Markov rewards of dimension d ≤ |Π_B|. Determining the exact complexity of minimal reward dimension d*—and the tight worst-case regret of scalar-Markov approximations—remains open.

## Formulation

In a controlled Markov process E = (S, A, T, γ, s_0) with discounted visitation vectors ρ^π, a consistent Set of Acceptable Policies (Π_G, Π_B) satisfies conv(P_G) ∩ P_B = ∅ and is threshold-realized by a d-dimensional Markov reward R : S × A → ℝ^d and c in ℝ^d if R ρ^π ≥ c iff π in Π_G (or Pareto-realized if Π_G is its Pareto-optimal policy set), with minimal realizing dimension d*(E, Π_G, Π_B). For a non-Markov-expressible objective U(π) (such as k-objective MORL, CVaR, or mean–variance), let E_approx(E, U) be the minimax optimal regret over all scalar Markov rewards R_scalar.

$$
\mathcal{E}_{\mathrm{approx}}(\mathcal{E},U):=\inf_{R_{\mathrm{scal}}}\sup_{\pi\in\arg\max J_{R_{\mathrm{scal}}}}\bigl[\sup_{\pi^*}U(\pi^*)-U(\pi)\bigr],\qquad d^*(\mathcal{E},\Pi_G,\Pi_B)\le k\in\mathrm{P}\text{ vs. }\mathrm{NP}\text{-complete}.
$$

First, what is the computational complexity of deciding d*(E, Π_G, Π_B) ≤ k (for both threshold and Pareto-optimal multidimensional Markov realizability, and general policy orderings)? Second, what are tight quantitative worst-case regret bounds E_approx(E, U) when a non-Markov-expressible multi-objective, risk-sensitive, or modal task is approximated by the best scalar Markov reward?

## What the evidence establishes

- **Abel et al. · Dec 2021** · [Theorems 4.1–4.5, pp. 5–8, p. 6](<https://proceedings.neurips.cc/paper_files/paper/2021/file/4079016d940210b4ae9ae7d41c4a2065-Paper.pdf#page=6>) — Shows scalar Markov SOAP realizability is solvable in polynomial time via LP for unbounded rewards and NP-hard for finite-valued rewards, without characterizing minimal multidimensional reward dimension.
- **Skalse & Abate · Jul 2023** · [Sections 3–5, pp. 4–7, and Section 7, p. 8, p. 8](<https://proceedings.mlr.press/v216/skalse23a/skalse23a.pdf#page=8>) — Derives necessary and sufficient conditions for scalar Markov expressivity of MORL, risk-sensitive, and modal tasks, explicitly leaving worst-case scalar-Markov approximation regret open.
- **Miura · 22 Jul 2023** · [Propositions 1–2, Corollary 1, and Section 4, pp. 3–4, p. 4](<https://arxiv.org/pdf/2307.12184v1#page=4>) — Proves every consistent deterministic SOAP is threshold-realizable in dimension d* ≤ |Π_B|, explicitly leaving Pareto-based realizability and the algorithm and complexity of minimal d* open.
- **Subramani et al. · 17 Feb 2024** · [Theorems 3.1–3.4 and Section 4.1, p. 9, p. 9](<https://arxiv.org/pdf/2310.11840v2#page=9>) — Constructs an expressivity hierarchy across 17 objective-specification formalisms using unbounded reward dimension, leaving bounded-dimension expressivity open.
- **Bowling et al. · 2 Dec 2026** · [Theorem 4.1, p. 6, and Section 7, pp. 7–8, p. 6](<https://arxiv.org/pdf/2212.10420v3#page=6>) — Characterizes exact scalar Markov reward expressivity via vNM and Temporal γ-Indifference axioms while exhibiting how constrained and risk-sensitive goals violate them.

Binary expressibility characterizations for exact scalar rewards, unbounded-dimension formalism Hasse diagrams, or polyhedral existence bounds d* ≤ |Π_B| without minimality complexity or quantitative scalar approximation regret do not settle these questions.

## Source

Joar Skalse, Alessandro Abate · [On the limitations of Markovian rewards to express multi-objective, risk-sensitive, and modal tasks](<https://proceedings.mlr.press/v216/skalse23a/skalse23a.pdf#page=8>) · UAI 2023 · PMLR 216 · Section 7, p. 8.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-761) · [All questions](../../../README.md)
