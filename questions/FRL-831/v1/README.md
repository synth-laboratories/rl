# Can finite-width, discrete-time stochastic neural TD and soft Q-learning converge with vanishing noise bias in the mean-field regime and provably beat NTK on general MDPs?

FRL-831 · Revision 1 · Open question · Adapted from the formulation of 14 Oct 2026 · [FrontierRL](https://frontierrltheory.com/questions/frl-831.html)

Representation learning › Feature-learning neural TD beyond NTK · Finite-width discrete-time mean-field semi-gradient TD and soft Q-learning · Uniform-in-time propagation of chaos, τ → 0 stability and general-MDP NTK separation

Two late 2026 breakthroughs push neural TD beyond lazy NTK linearization: continuous-time population mean-field semi-gradient TD converges exponentially in W_2 when entropic noise satisfies ρτ strictly greater than L_p, and finite-width ReLU TD exhibits feature evolution on a constructed quadratic-feature MDP. Quantitative finite-width, discrete-time, vanishing-noise convergence and general-MDP separations over NTK remain open.

## Formulation

Represent a two-layer neural value function by parameter law ν in P_2(ℝ^d), V(s; ν) = ∫ φ(s; θ) ν(dθ), with frozen-target objective F(μ, ν) = (1/2) E[(r + γ V(s'; μ) − V(s; ν))^2] + (λ/2) ∫ ‖θ‖^2 ν(dθ) − τ H(ν), target sensitivity L_p, and uniform log-Sobolev constant ρ. Under continuous-time population McKean–Vlasov semi-gradient dynamics, ρτ strictly greater than L_p yields exponential W_2 contraction to ν* with bias O(√(τ/(1 − γ))), creating a direct tension between stability (τ bounded away from 0) and vanishing Bellman bias (τ → 0). Meanwhile, finite-width ReLU feature evolution is proved only on specially constructed quadratic-feature episodic MDPs.

$$
\mathbb{E}\bigl[W_2^2(\nu_M^{(k)},\nu^*)\bigr]\le C_1 e^{-c\eta k}+C_2\Bigl(\frac{1}{M}+\eta+\frac{\sigma_{\mathrm{SGD}}^2}{B}\Bigr)\quad\text{with }\tau\to 0\text{ and general-MDP NTK gap}.
$$

First, for M-particle discrete-time stochastic neural semi-gradient TD and soft Q-learning, can one prove uniform-in-time propagation of chaos (1/M), time-discretization (η), and Markovian SGD convergence bounds, while breaking the strong-noise stability barrier ρτ strictly greater than L_p so that last-iterate convergence and vanishing Bellman bias (τ → 0) hold simultaneously? Second, on general non-quadratic and off-policy MDPs (and deep L ≥ 3 networks), what polynomial sample-complexity separation separates feature-learning finite-width neural TD/Q-learning from fixed-kernel NTK TD?

## What the evidence establishes

- **Chizat · 2 Feb 2022** · [Theorem 3.2 and Section 4, pp. 3–7, p. 3](<https://arxiv.org/pdf/2202.01009v1#page=3>) — Establishes exponential convergence and annealing for conservative mean-field Langevin dynamics in supervised optimization, without non-conservative bootstrapped TD vector fields.
- **Nitanda et al. · 25 Jan 2022** · [Theorem 1, pp. 4–6, p. 4](<https://arxiv.org/pdf/2201.10469v1#page=4>) — Proves log-Sobolev convergence rates for mean-field Langevin flows under convex functionals, providing the convex-analytic baseline extended by Settai, Kozuno, and Ito.
- **Settai et al. · 14 Oct 2026** · [Theorems 1–2, p. 8, and Section 6, p. 11, p. 11](<https://arxiv.org/pdf/2610.20014v1#page=11>) — Proves the first exponential last-iterate W_2 convergence of continuous-time population mean-field semi-gradient TD and soft Q-learning under ρτ strictly exceeding L_p, explicitly leaving finite-width, time-discretization, and SGD counterparts open.
- **Li et al. · 3 Nov 2026** · [Section 1, pp. 1–2, Theorem 5.2, p. 7, and Theorem 5.10, p. 17, p. 17](<https://arxiv.org/pdf/2611.04158v1#page=17>) — Proves the first finite-width two-layer ReLU feature evolution and 2(d + 1)-fold signal gain over lazy head-only TD on a constructed smooth quadratic-feature MDP, leaving general non-quadratic, deep, and off-policy MDPs open.

Lazy NTK neural TD bounds where features stay frozen near initialization, finite-horizon [0, T] propagation of chaos without uniform-in-time stability, continuous-time population PDEs requiring τ bounded away from zero, or feature-evolution proofs restricted to bespoke quadratic-feature MDPs do not settle quantitative feature-learning Deep TD.

## Source

Haruki Settai, Tadashi Kozuno, Shinji Ito · [On the Convergence of Semi-Gradient TD: A Mean Field Perspective](<https://arxiv.org/pdf/2610.20014v1#page=11>) · arXiv 2610.20014v1 · Theorems 1–2, p. 8, and Section 6, Scope and limitations, p. 11.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-831) · [All questions](../../../README.md)
