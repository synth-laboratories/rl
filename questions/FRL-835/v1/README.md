# What is the optimal gap-dependent pseudo-regret for stochastic decision-theoretic online learning under pure ε-differential privacy?

FRL-835 · Revision 1 · Open question · Adapted from the formulation of Jul 2024 · [FrontierRL](https://frontierrltheory.com/questions/frl-835.html)

Learning theory › Gap-dependent differentially private online experts · Stochastic full-information decision-theoretic online learning under pure ε-DP · Multi-scale gap-dependent pseudo-regret versus log T and log K privacy penalties

Without privacy, Follow-the-Leader attains horizon-free O(log K / Δ_min) pseudo-regret in stochastic full-information experts. Under pure ε-differential privacy, RNM-FTNL matches the Ω(log K / min{Δ_min, ε}) lower bound when all suboptimal gaps tie, yet degrades by a multiplicative log T factor on doubling-gap instances—leaving the exact instance-dependent privacy rate open.

## Formulation

Consider stochastic decision-theoretic online learning (full-information experts) with K actions and i.i.d. [0, 1]-valued losses ℓ_{j, t} having means μ* = μ_1 ≤ μ_2 ≤ ... ≤ μ_K and gaps Δ_j = μ_j − μ*, Δ_min = Δ_2. At each round t ≤ T, the learner selects I_t in [K], suffers ℓ_{I_t, t}, and observes the full vector ℓ_t. A randomized mechanism M is pure ε-differentially private if adjacent loss sequences differing in one round satisfy Pr(M(ℓ_{1:t}) in D) ≤ e^ε Pr(M(ℓ'_{1:t}) in D) for all t ≤ T and measurable D. Define dyadic gap brackets J_m = {j in [K] : 2^{m−1} Δ_min ≤ Δ_j ≤ 2^m Δ_min} with Δ^(m) = 2^{m−1} Δ_min.

$$
\Omega\Bigl(\frac{\log K}{\min\{\Delta_{\min},\varepsilon\}}\Bigr)\le\inf_{\mathcal{M}\text{ is }\varepsilon\text{-DP}}\mathrm{PseudoReg}_T(\mathcal{M};\Delta)\le O\Bigl(\frac{\log K}{\Delta_{\min}}+\frac{\log K\log T}{\varepsilon}\Bigr).
$$

Determine the sharp gap-dependent minimax pseudo-regret for pure ε-DP stochastic DTOL across arbitrary gap vectors Δ = (Δ_2, ..., Δ_K)—in particular on the doubling-gaps construction—resolving whether the horizon-independent rate O(log K / min{Δ_min, ε}) is achievable, whether RNM-FTNL satisfies the Uniform Hypothesis yielding O((log^2 K)/ε), or whether a super-Ω(log K / ε) lower bound forces a log K or log T penalty.

## What the evidence establishes

- **Hu & Mehta · Jul 2024** · [Section 1, Definition 1, Eqs. (1)–(2), and Section 2, Eqs. (3)–(4), p. 2, p. 2](<https://proceedings.mlr.press/v247/hu24a/hu24a.pdf#page=2>) — Summarizes the tight worst-case pure ε-DP DTOL rate and records RNM-FTNL's dyadic-bracket gap-dependent upper bound O(log K / Δ_min + ∑_{m : nonempty J_m, Δ^(m) exceeding ε} (1 + log |J_m|)/ε) against the Ω(log K / min{Δ_min, ε}) lower bound.
- **Hu & Mehta · Jul 2024** · [Section 2, Doubling Gaps Construction and Uniform Hypothesis, pp. 3–4, p. 3](<https://proceedings.mlr.press/v247/hu24a/hu24a.pdf#page=3>) — Constructs the √K-group doubling-gaps instance where larger suboptimal gaps paradoxically worsen RNM-FTNL's bound to O(log K / Δ_min + (log K log T)/ε), shows the Uniform Hypothesis would tighten it to O((log^2 K)/ε), and leaves the exact rate open.
- **Jourdan & Azize · Dec 2025** · [Theorem 7, p. 9, p. 9](<https://papers.neurips.cc/paper_files/paper/2025/file/96cf59aa75ff4c283e698913e690e6ec-Paper-Conference.pdf#page=9>) — Establishes instance-dependent differentially private pure-exploration bounds for Bernoulli best-arm identification via DP-TT, contrasting with the unresolved full-information gap-dependent privacy penalty in stochastic DTOL.
- **Azize & Basu · Jun 2024** · [Section 3, pp. 4–5, p. 4](<https://proceedings.mlr.press/v247/azize24a/azize24a.pdf#page=4>) — Isolates a parallel unresolved gap between upper and lower privacy-dependent regret rates in linear contextual bandits under joint differential privacy.

Worst-case gap-independent pure ε-DP rates Θ̃(√(T log K) + (log K log T)/ε), uniform-gap instances where all Δ_j equal Δ_min, approximate (ε, δ)-DP relaxations, or non-private FTL guarantees do not settle the multi-scale gap-dependent rate under pure ε-DP.

## Source

Bingshan Hu, Nishant A. Mehta · [Open Problem: Optimal Rates for Stochastic Decision-Theoretic Online Learning Under Differentially Privacy](<https://proceedings.mlr.press/v247/hu24a/hu24a.pdf#page=2>) · COLT 2024 · PMLR 247 · Sections 1–2, Eqs. (1)–(4), pp. 1–4, p. 2.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-835) · [All questions](../../../README.md)
