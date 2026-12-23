# How much profit is lost while learning to pay for accurate information?

FRL-575 · Revision 1 · Open question · Adapted from the formulation of 15 Mar 2023 · [FrontierRL](https://frontierrltheory.com/questions/frl-575.html)

Learning theory › Information acquisition · Online scoring with observable effort · Cumulative regret

A scoring rule can make an evaluator report beliefs truthfully while also changing how much effort they spend acquiring information. How does learning the right score affect cumulative regret?

## Formulation

Use the observed-effort model of Sections 2.1–2.2. Fix the finite sizes of the effort, signal, outcome and decision sets, bounds on scores and utilities, and a positive margin, all independent of T. For each effort the agent knows its fixed cost and the fixed joint distribution of signal and outcome. The principal knows the decision utility u and receives a bounded nonnegative proper scoring rule per effort that makes this effort better for the agent than any other by more than the margin. In each round the principal posts a bounded nonnegative proper score S. The agent chooses an effort maximizing expected payment minus cost. A fresh signal and outcome are drawn for that effort. The agent sees the signal and reports its posterior σ over outcomes. Truthful reporting breaks ties among reports, and effort ties favor the principal. The principal observes the effort and report, chooses a decision maximizing posterior expected utility, learns the outcome ω and earns utility minus payment. Properness means that reporting the true belief maximizes expected payment for any belief, allowing equality.

$$
\inf_\pi\sup_{I\in\mathcal I}\left[T\max_{S\in\mathcal S}h_I(S)-\mathbb E_I^{\pi}\sum_{t=1}^T \bigl(u(a^*(\sigma_t),\omega_t)-S_t(\sigma_t,\omega_t)\bigr)\right]
$$

What is the sharp order in T up to logarithmic factors? Take the infimum over adaptive policies and the supremum over all admissible instances, including public inputs, which may vary with T. The benchmark h is the principal’s expected profit under a fixed proper score and the same tie conventions. Seek an upper bound for every fixed choice of sizes, bounds and margin, and a matching lower bound for some fixed choice. Is the T^(2/3) upper rate tight?

## What the evidence establishes

- **Chen et al. · Jul 2023** · [Theorem 4.1, p. 8, and Assumption 3.1 and Lemma 3.2, pp. 5–6, p. 8](<https://proceedings.mlr.press/v202/chen23ah/chen23ah.pdf#page=8>) — Theorem 4.1 gives a T^(2/3) upper bound up to logarithms and fixed model parameters. The linear lower bound of Lemma 3.2 uses a class without the action-informed oracle. Corollaries 4.2–4.3 impose extra structure to obtain oracle rules.
- **Wang et al. · 23 May 2025** · [Theorem 1 and Sections 5.1–5.2, pp. 8–9, p. 8](<https://arxiv.org/pdf/2505.17379v1#page=8>) — With the same effort witnesses, best-rule identification takes order inverse squared accuracy up to logarithms at fixed parameters. This bounds the loss of the final recommendation. Cumulative regret also charges exploratory offers.
- **Zhu et al. · 19 May 2023** · [Theorems 6–7, Section 4, pp. 12–13, p. 13](<https://arxiv.org/pdf/2211.05732v3#page=13>) — The T^(2/3) lower bound for linear contracts with two outcomes and a fixed agent type uses outcome-only feedback and does not constrain the effort count to a fixed finite number. It supplies no action-informed scoring rules.
- **Bacchiocchi et al. · 20 Jul 2026** · [Theorem 1.1, PDF p. 5 and printed p. 3, and Section 3.1, PDF pp. 10–11 and printed pp. 8–9, p. 10](<https://arxiv.org/pdf/2503.01701v2#page=10>) — With a small finite number of hidden efforts, the proportional outcome-contract problem has a square-root horizon bound up to logarithms. The learner and comparator choose a scalar contract, without an effort label or posterior report.
- **Wu et al. · 2 Jul 2024** · [Section 3, Corollaries 2.1–2.3, with p. 7 for direct incentives, p. 8](<https://arxiv.org/pdf/2407.01458v2#page=8>) — Square-root regret holds for direct action-contingent payment or a known-cost indirect case. The unknown-cost indirect bandit result gives a T^(2/3) upper bound with extra assumptions. These results concern action- or outcome-contingent contracts without the observed posterior report.
- **Poiani et al. · 4 Jun 2026** · [Section 2 p. 4 and Theorems 3–4 pp. 8–9, p. 8](<https://arxiv.org/pdf/2606.06125v1#page=8>) — A binary effort problem with one fixed unknown scalar cost type, public base costs and public outcome laws admits a square-root regret rate up to logarithms. It uses outcome-only payments and feedback.

Each query to the agent costs one of the T rounds. The supplied scores reveal no free responses to other rules. Computation is unrestricted. The authors ask for a regret lower bound. This formulation holds all four alphabet sizes fixed and asks for a matching rate.

## Source

Siyu Chen, Jibang Wu, Yifan Wu, Zhuoran Yang · [Learning to Incentivize Information Acquisition: Proper Scoring Rules Meet Principal-Agent Model](<https://proceedings.mlr.press/v202/chen23ah/chen23ah.pdf#page=9>) · ICML 2023 · Section 4 after Corollary 4.4, p. 9, p. 9.

[Chen et al., arXiv v1, Section 4, pp. 15–16](<https://arxiv.org/pdf/2303.08613v1#page=15>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-575) · [All questions](../../../README.md)
