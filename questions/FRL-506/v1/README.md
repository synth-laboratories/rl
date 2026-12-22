# Can we decide the exact worst-case value across hidden environments?

FRL-506 · Revision 1 · Open question · Posed 30 Jun 2025 · [FrontierRL](https://frontierrltheory.com/questions/frl-506.html)

Planning › Robust planning · Finite hidden static environments · Exact worst-case parity value

A controller must cope with one of several possible worlds. It sees the states but has to infer which transition rules apply. Can we decide whether the supremum of its worst-case success probability reaches a specified threshold?

## Formulation

The input gives a finite nonempty state space S, a finite nonempty action set A, a starting state s₀ and a finite nonempty list E of transition kernels Pₑ on the same states and actions. Every transition probability is rational. An adversary selects a single e before play, without revealing it to the controller, and the kernel stays fixed throughout the infinite run. A common randomized strategy σ can use the entire history of observed states and its own past actions in sequence. No finite memory restriction is imposed. A priority function p assigns each state a nonnegative integer. The run satisfies the parity objective Ω if the smallest priority occurring infinitely often is even. The input also supplies a rational threshold λ in [0,1].

$$
V_{\mathrm{uni}}=\sup_{\sigma}\min_{e\in E}\Pr^{\sigma}_{P_e,s_0}(\Omega)\;\ge\;\lambda
$$

Does a single algorithm halt on every finite rational input and decide this inequality correctly, including equality? The supremum definition selects the exact value comparison, which can differ from asking about existence of a strategy that attains the threshold. Explicit rational inputs and actions available at every state fix the finite encoding. The policy must be common across all hidden levels.

## What the evidence establishes

- **Raskin & Sankur · Dec 2014** · [Theorems 16 and 17, p. 11](<https://drops.dagstuhl.de/storage/00lipics/lipics-vol029-fsttcs2014/LIPIcs.FSTTCS.2014.531/LIPIcs.FSTTCS.2014.531.pdf#page=11>) — The founding two-environment model has a decidable reachability gap problem with environment-specific thresholds. That gap problem is already NP-hard.
- **Chatterjee et al. · 30 Jun 2025** · [Theorem 13 and Theorem 17, p. 16, p. 13](<https://drops.dagstuhl.de/storage/00lipics/lipics-vol334-icalp2025/LIPIcs.ICALP.2025.150/LIPIcs.ICALP.2025.150.pdf#page=13>) — Limit-sure parity winning is PSPACE-complete and polynomial-time solvable with a fixed number of environments. The quantitative gap problem admits a double-exponential-space algorithm.
- **Bordais & Raskin · Jul 2026** · [Theorem 11 and Theorem 15, p. 11, p. 10](<https://drops.dagstuhl.de/storage/00lipics/lipics-vol374-icalp2026/LIPIcs.ICALP.2026.171/LIPIcs.ICALP.2026.171.pdf#page=10>) — The universal parity value equals the infimum of prior values over all distributions on the environments. The gap problem is in EXPSPACE for binary transition probabilities and in PSPACE for unary probabilities.
- **Brice et al. · 13 Nov 2026** · [Theorem 1, p. 7](<https://arxiv.org/pdf/2605.07537v2#page=7>) — Exact and approximate finite-horizon threshold problems are PSPACE-complete for multi-environment POMDPs under the paper's input conventions.
- **Raskin · 24 Aug 2026** · [Section 2.5, Problem 9 on pp. 6–7 and Section 3.3, p. 10, p. 7](<https://drops.dagstuhl.de/storage/00lipics/lipics-vol391-concur2026/LIPIcs.CONCUR.2026.4/LIPIcs.CONCUR.2026.4.pdf#page=7>) — Raskin also flags exact comparison for the simpler reachability objective. The survey writes strategies on state histories. Our convention follows the original parity paper and lets the controller recall its own actions.
- **Suilen & Pérez · 14 Dec 2026** · [Corollary 46 and Lemma 36, p. 33, p. 39](<https://arxiv.org/pdf/2612.22698v1#page=39>) — Exact static robust reachability and parity thresholds are already undecidable for general nonrectangular rational polytopes. The hardness uses a continuum of transition kernels with coupled probabilities. Here the input lists finitely many individual kernels.

The finite list describes whole transition kernels and may couple uncertainty across states. The choice remains fixed for the run. The task concerns a known family and unbounded-horizon planning. A finite precision promise, a fixed known prior, or arbitrary continuous polytopes changes the decision problem.

## Source

Krishnendu Chatterjee, Laurent Doyen, Jean-François Raskin, Ocan Sankur · [The Value Problem for Multiple-Environment MDPs with Parity Objective](<https://drops.dagstuhl.de/storage/00lipics/lipics-vol334-icalp2025/LIPIcs.ICALP.2025.150/LIPIcs.ICALP.2025.150.pdf#page=16>) · ICALP 2025 · Section 5, final paragraph after Theorem 17, with the definition of value on p. 2 and strategy and objective definitions on pp. 4–6, p. 16.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-506) · [All questions](../../../README.md)
