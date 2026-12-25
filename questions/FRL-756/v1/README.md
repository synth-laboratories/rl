# Can finding the von Neumann winner under general non-transitive trajectory preferences in multi-step MDPs be reduced to single-player stochastic RL?

FRL-756 · Revision 1 · Open question · Adapted from the formulation of 25 Jun 2023 · [FrontierRL](https://frontierrltheory.com/questions/frl-756.html)

Learning theory › Single-player RL reduction for non-transitive MDP RLHF · Multi-step unknown-transition episodic MDPs with non-transitive trajectory preferences · Black-box reduction to stochastic RL and Õ(poly(d, H)/ε^2) episode complexity

For utility-based RLHF, preference learning reduces cleanly to single-player stochastic RL without statistical overhead. Under general non-transitive trajectory preferences in multi-step unknown-transition MDPs, existing reductions require adversarial MDPs (degrading to O(d^7 H^14 / ε^7) in linear MDPs) or intractable POMG OMLE—leaving a direct single-player stochastic RL reduction open.

## Formulation

Consider an episodic MDP (S, A, H, P) with unknown transition kernel P in P and a general, possibly non-transitive trajectory preference oracle M : T × T → [0, 1] (with M(τ, τ') + M(τ', τ) = 1) in a known class M_pref. Let M(π_1, π_2) = E_{τ_1 ~ π_1, τ_2 ~ π_2}[M(τ_1, τ_2)]. A policy π̂ is an ε-approximate von Neumann winner if its duality gap satisfies DG(π̂) = max_{π in Π} M(π, π̂) − 1/2 ≤ ε.

$$
\mathrm{Reg}_K(\mathcal{O})\le\widetilde{O}(\mathrm{poly}(d,H)\sqrt{K})\Longrightarrow \exists\,\mathcal{A}(\mathcal{O}):\mathrm{DG}(\hat{\pi})\le\varepsilon\text{ in }\widetilde{O}(\mathrm{poly}(d,H)\varepsilon^{-2})\text{ episodes}.
$$

Given a black-box single-player stochastic RL oracle achieving Õ(poly(d, H) √K) regret, does there exist a reduction finding an ε-approximate von Neumann winner under general non-transitive trajectory preferences in multi-step unknown-transition MDPs in Õ(poly(d, H) / ε^2) episodes—or is there a provable separation showing adversarial-MDP or Markov-game hardness is unavoidable?

## What the evidence establishes

- **Wang et al. · 3 Nov 2023** · [Theorems 11–13 and Example 5, pp. 9–12, and Section 5, Open Problem 2, p. 13, p. 13](<https://arxiv.org/pdf/2306.14111v2#page=13>) — Proves utility-based RLHF reduces cleanly to stochastic RL, gives adversarial-MDP and POMG-OMLE reductions for general preferences, and explicitly poses reducing multi-step general-preference von Neumann winner learning to single-player stochastic RL as Open Problem 2.
- **Swamy et al. · 8 Jan 2024** · [Sections 3–4, pp. 4–8, p. 6](<https://arxiv.org/pdf/2401.04056v1#page=6>) — Handles non-Markovian and non-transitive preferences via self-play using an adversarial no-regret policy optimization subroutine rather than a single-player stochastic RL oracle.
- **Ye et al. · 11 Feb 2024** · [Sections 3–4, pp. 6–10, p. 8](<https://arxiv.org/pdf/2402.07314v1#page=8>) — Analyzes online iterative KL-regularized RLHF under general preference models in the single-step contextual bandit setting without unknown multi-step MDP transitions.
- **Wu et al. · 4 Oct 2024** · [Section 3, Theorem 3.1, pp. 4–6, p. 5](<https://arxiv.org/pdf/2405.00675v5#page=5>) — Proves self-play preference optimization convergence in deterministic autoregressive generation via multiplicative weights, not stochastic multi-step unknown-transition MDPs.

Contextual-bandit or deterministic-transition autoregressive Nash alignment algorithms (H = 1 or known transitions), final-state-only adversarial-MDP reductions with degraded ε^(−7) rates, or computationally intractable POMG OMLE algorithms do not resolve the single-player stochastic RL reduction problem.

## Source

Yuanhao Wang, Qinghua Liu, Chi Jin · [Is RLHF More Difficult than Standard RL? A Theoretical Perspective](<https://arxiv.org/pdf/2306.14111v2#page=13>) · NeurIPS 2023 · arXiv 2306.14111v2 · Section 5, Open Problem 2, p. 13, and Sections 4.1–4.3, pp. 9–12.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-756) · [All questions](../../../README.md)
