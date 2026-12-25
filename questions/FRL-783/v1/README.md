# What is the minimax regret of learning with options in Semi-Markov Decision Processes, and do unbounded sub-exponential option durations intrinsically degrade asymptotic option regret?

FRL-783 · Revision 1 · Open question · Adapted from the formulation of 25 Mar 2017 · [FrontierRL](https://frontierrltheory.com/questions/frl-783.html)

Exploration › Minimax SMDP regret and unbounded sub-exponential option durations · Communicating and finite-horizon Semi-Markov Decision Processes with Markov options · Sharp (D, T_max, Var[τ]) SMDP minimax regret and sub-exponential asymptotic regret ratio

In communicating SMDPs with bounded option durations in [T_min, T_max], UCRL-SMDP incurs Õ((D√S + T_max)√(S O n)) regret against the Ω((√D + √T_max)√(S O n)) lower bound, while any option that can revisit states has unbounded sub-exponential duration—inducing a √(log n) factor that makes the asymptotic regret ratio versus primitive-action UCRL exceed one. Whether this sub-exponential penalty is intrinsic and what sharp minimax duration rates hold remain open.

## Formulation

Augment an MDP (S, A, p, r) with O Markov options O inducing an SMDP M_O = (S_O, O, p_O, r_O, τ_O) of diameter D_O, per-step reward bound 1, and random holding times τ(s, o) over n decision steps (T_n = Σ_{i=1}^n τ_i primitive steps). For bounded durations τ in [T_min, T_max], UCRL-SMDP achieves Õ((D√S + T_max)√(S O n)) versus Ω((√D + √T_max)√(S O n)). Whenever an option can revisit states before terminating, τ(s, o) is sub-exponential (never sub-Gaussian), causing UCRL-SMDP's leading term to grow by O(√(log(n/δ))) and driving the regret ratio R(M, n) := Δ(M_O, A_O, n) / Δ(M, A_prim, T_n) above 1 as n → ∞. In finite-horizon SMDPs, FH-SMDP-UCRL pays Õ(√(S O K d^2)(√T_2 + √S H)) and online option learning incurs Õ(K^(2/3)).

$$
\Omega\bigl((\sqrt{D}+\sqrt{T_{\max}})\sqrt{SOn}\bigr)\le\Delta(M_{\mathcal{O}},n)\le\widetilde{O}\bigl((D\sqrt{S}+T_{\max})\sqrt{SOn}\bigr),\qquad\mathcal{R}_{\mathrm{subexp}}(M,n)\ \text{vs.}\ 1.
$$

First, determine the sharp minimax regret dependence on diameter D and holding-time scale T_max or Var[τ] in communicating and finite-horizon SMDPs (and close the K^(2/3)-to-√K gap for learning options online). Second, resolve whether unbounded sub-exponential option holding times genuinely destroy the asymptotic regret advantage of options over primitive actions or admit an algorithm avoiding the growing √(log n) penalty.

## What the evidence establishes

- **Fruit & Lazaric · Apr 2017** · [Section 4, Theorems 1–2, pp. 5–6, and Section 5, Lemma 3, pp. 6–7, p. 7](<https://proceedings.mlr.press/v54/fruit17a/fruit17a.pdf#page=7>) — Derives the first SMDP upper and lower regret bounds and explicitly poses both the √(D S) and √T_max gap and whether asymptotic degradation under sub-exponential option durations is an artefact of the proof or an intrinsic weakness of options.
- **Drappo et al. · 10 May 2023** · [Section 6, Theorems 6.1–6.2, pp. 4–6, p. 6](<https://arxiv.org/pdf/2305.06936v1#page=6>) — Extends option-dependent SMDP regret analysis to finite-horizon MDPs via FH-SMDP-UCRL with second-moment duration T_2, leaving variance tightening and closing the K^(2/3)-to-√K online option-learning gap open.
- **Drappo et al. · Aug 2024** · [Lemma 4.2 and Theorem 4.3, p. 8, p. 8](<https://rlj.cs.umass.edu/2024/papers/RLJ_RLC_2024_110.pdf#page=8>) — Analyzes two-level option learning through concentrability parameters without resolving minimax SMDP holding-time scaling or sub-exponential option duration penalties.

Parameter-free empirical-Bernstein extensions matching UCRL-SMDP's leading order, offline SMDP suboptimality bounds, two-level option concentrability analyses, or fixed-option library selection problems do not settle the √T_max minimax gap or the intrinsic status of sub-exponential holding-time degradation.

## Source

Ronan Fruit, Alessandro Lazaric · [Exploration–Exploitation in MDPs with Options](<https://proceedings.mlr.press/v54/fruit17a/fruit17a.pdf#page=7>) · AISTATS 2017 · Section 4, Theorems 1–2, pp. 5–6, and Section 5, Lemma 3 and open question, pp. 6–7, p. 7.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-783) · [All questions](../../../README.md)
