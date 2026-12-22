# How large is the gap between information-optimal and relaxed policy evaluation?

FRL-381 · Revision 1 · Open question · Posed 4 Feb 2025 · [FrontierRL](https://frontierrltheory.com/questions/frl-381.html)

Exploration › Adaptive policy evaluation · One controlled trajectory · Characteristic time

When the same data must support many policies and reward functions, a characteristic time gives an information-based lower bound on exploration. A computable convex relaxation replaces that bound with a potentially larger quantity.

## Formulation

Take a finite discounted MDP M with unknown transitions P and γ in (0,1), communicating and aperiodic under the uniform policy. A finite set Π of deterministic target policies and a known finite or convex state reward set Rπ in [0,1]^S for each π are supplied. Let ε be in (0,1/[2(1−γ)]). Each policy has a discounted value from every state. The goal is simultaneous ε-accuracy for all these value vectors from one controlled trajectory. Let ω be a strictly positive normalized state-action allocation satisfying the stationary flow equations. Define ρπ,r(s,s′)=Vπ,r(s′)−E_{P(·|s,π(s))}Vπ,r. Assume that at each state there is a policy-reward pair with max over s′ of |ρπ,r(s,s′)| greater than 2ε/γ.

$$
U_\varepsilon(\omega;M)-T_\varepsilon(\omega;M)
$$

How does the gap depend on P, γ, ε, the policy and reward sets, and ω? T is the reciprocal of the infimum of the ω-weighted KL divergence from P to P′ over pairs (π,r) and alternative transitions P′. Keep the discount, state and action spaces and that reward fixed. KL is taken from the true row to the alternative row. Require P to be absolutely continuous relative to P′ rowwise and the two values for the pair to differ in sup norm by more than 2ε. U is the supremum over supplied pairs of the maximum over states of γ² maxₛ′|ρπ,r(s,s′)|²/[2ε²(1−γ)²ω(s,π(s))]. The focus on positive stationary allocations is editorial.

## What the evidence establishes

- **Russo & Pacchiano · Jul 2025** · [Theorem 4.7 and Equation (6), p. 7](<https://raw.githubusercontent.com/mlresearch/v267/main/assets/russo25a/russo25a.pdf#page=7>) — Proves that the relaxed characteristic time U is at least the information-based T and that U is convex as a function of the allocation.
- **Russo & Pacchiano · Jul 2025** · [Theorem 4.4 and Example 4.6, p. 6](<https://raw.githubusercontent.com/mlresearch/v267/main/assets/russo25a/russo25a.pdf#page=6>) — Any algorithm giving simultaneous ε-accurate evaluation with confidence 1−δ has an asymptotic expected transition cost at least the infimum of T over feasible allocations times log(1/δ). The example shows that the alternative-model set can be nonconvex.
- **Russo & Pacchiano · Jul 2025** · [Theorem 5.2, Assumption 5.1, p. 8](<https://raw.githubusercontent.com/mlresearch/v267/main/assets/russo25a/russo25a.pdf#page=8>) — Under the unique interior optimizer assumption, MR-NaS guarantees simultaneous PAC evaluation and an asymptotic expected transition cost bounded above by four times the optimized U multiplied by log(1/δ).
- **Khamaru et al. · 16 Mar 2020** · [Theorems 1 and 2, pp. 9 and 14, p. 9](<https://arxiv.org/pdf/2003.07337v1#page=9>) — For a single discounted Markov reward process with synchronous generative sampling, local minimax risk and a variance-reduced TD algorithm match up to logarithms under sample-size conditions. This leaves the gap for multi-policy online stationary allocations uncharacterized.

This is a gap between fixed-allocation characteristic times for value vectors, rather than a gap between best-policy identification algorithms.

## Source

Alessio Russo, Aldo Pacchiano · [Adaptive Exploration for Multi-Reward Multi-Policy Evaluation](<https://raw.githubusercontent.com/mlresearch/v267/main/assets/russo25a/russo25a.pdf#page=7>) · ICML 2025 · Section 4.3, paragraph following Theorem 4.7, with Equation (2) on p. 5 and Equation (6) on p. 7, p. 7.

[Original formulation · February 2025 preprint, p. 8](<https://arxiv.org/pdf/2502.02516v1#page=8>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-381) · [All questions](../../../README.md)
