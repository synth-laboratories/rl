# Does strict truthfulness force √(NT) regret with N forecasters?

FRL-557 · Revision 1 · Conjecture · Adapted from the formulation of 17 Feb 2025 · [FrontierRL](https://frontierrltheory.com/questions/frl-557.html)

Learning theory › Sequential learning and incentives · Full-information forecasting · Worst-case belief regret

A forecaster may distort a report today to increase the chance of being chosen later. How much prediction error does it cost to make honesty strictly optimal for each future selection date?

## Formulation

Let N experts face T rounds, with 2≤N≤T. A randomized mechanism selects Iₜ from the prefix of reports and outcomes strictly before t. It uses that expert’s report as its forecast. At the end of the round it observes every report and the binary outcome oₜ. The loss of a forecast p is (p−oₜ)². Write bᵢ,ₜ for expert i’s probability of outcome one. Require strict online incentive compatibility under belief independence. For each expert i and any product law over rounds for the pairs of outcome and other experts’ reports, the outcome marginals define i’s truthful reports. Within a round, the outcome and those reports may be dependent. After any fixed prefix ending just before t, consider each selection date u from t+1 through T+1. The selection after the last round is used only for the incentive test. Under that expert’s law and the mechanism’s randomness, the probability of selecting i at u must be strictly greater for the truthful vector on rounds t through u−1 than for each distinct fixed vector on those rounds. Both comparisons use the same prefix and future law.

$$
\sup_{b\in[0,1]^{N\times T},\,o\in\{0,1\}^{T}}\mathbb E\!\left[\sum_{t=1}^T(b_{I_t,t}-o_t)^2-\min_{1\le i\le N}\sum_{t=1}^T(b_{i,t}-o_t)^2\right]\ \geq\ c\sqrt{NT}
$$

Is there a universal positive constant c such that this bound holds for every admitted N and T and every such mechanism? For regret, fix the entire table of beliefs and one common outcome path before play. All experts report their beliefs truthfully. Only the mechanism is random. The comparator is the best single expert in hindsight.

## What the evidence establishes

- **Komiyama et al. · 17 Feb 2025** · [Theorem 2, with Theorem 1 on p. 7 and Theorem 6 on p. 17, p. 9](<https://arxiv.org/pdf/2502.11483v1#page=9>) — FPL-ELF achieves expected regret O(√(NT) log T) under the stated incentive condition. Theorem 6 shows that a variant drawing lottery losses independently for each expert can violate the condition.
- **Freeman et al. · Jul 2020** · [Theorem 3.1 and Section 5 on pp. 7–8, p. 4](<https://proceedings.mlr.press/v119/freeman20a/freeman20a.pdf#page=4>) — Weighted-score updates achieve O(√(T log N)) regret when experts care only about the next selection. A different mechanism, ELF-X, meets a forward-looking incentive condition. The regret evidence for that mechanism is empirical.
- **Frongillo et al. · 10 Jun 2021** · [Theorem 6, Section 6, p. 16](<https://arxiv.org/pdf/2102.08358v2#page=16>) — Follow-the-regularized-leader achieves sublinear belief regret for experts using undominated strategies under an approximate truthfulness guarantee. The model fixes beliefs throughout play.

This specializes the authors’ full-information conjecture to scoring one selected forecast with binary Brier loss in the range T≥N. Scoring a weighted average of forecasts, requiring truthfulness only for the next selection, or allowing approximate truthfulness changes the comparison.

## Source

Junpei Komiyama, Nishant A. Mehta, Ali Mortazavi · [No-Regret Incentive-Compatible Online Learning under Exact Truthfulness with Non-Myopic Experts](<https://arxiv.org/pdf/2502.11483v1#page=16>) · arXiv 2502.11483v1 · Section 6, Conjectured lower bound, p. 16.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-557) · [All questions](../../../README.md)
