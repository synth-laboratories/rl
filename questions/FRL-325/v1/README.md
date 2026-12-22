# Can immediate signals neutralize reward delay while the best arm changes?

FRL-325 · Revision 1 · Conjecture · Posed 3 Jun 2020 · [FrontierRL](https://frontierrltheory.com/questions/frl-325.html)

Learning theory › Delayed switching bandits · Immediate intermediate signals · Dynamic regret

An action can give an immediate intermediate signal whose link to eventual reward remains stable even when the popularity of that signal changes. Can the learner adapt at the optimal switching-bandit rate while paying the cost of delay only once?

## Formulation

For T rounds the learner chooses an arm Aₜ among K≥2 and immediately observes a signal Sₜ among S≥2 categories, drawn from pₜ(·|Aₜ) conditional on the prior history and choice. The unknown joint action-to-signal kernel is fixed in advance and changes at Γ_T instants over the horizon. A reward Yₜ in [0,1] is generated from a fixed unknown signal-dependent law with mean θₛ, conditional on that signal and independently of the past and action. The reward for pull t is revealed at the end of round t+D, for known positive integer D. Let ρₜ(a)=∑ₛpₜ(s|a)θₛ, with a unique maximizer at each round. The learner knows K, S, T and D and sees only the chosen signals and arrived rewards.

$$
\mathbb E\!\left[\sum_{t=1}^T(\max_a\rho_t(a)-\rho_t(A_t))\right]\le\widetilde O\left(\sqrt{(\Gamma_T+1)KST}+D\right)
$$

Can one learner attain the displayed expected dynamic pseudo-regret bound uniformly over these environments even when the number and locations of the changes are unknown? The expectation is over the learner and all sampled data. As in the paper, take S fixed, so constants may depend on it. The expectation convention and explicit unknown change count specify a fully adaptive reading of the authors’ conjecture.

## What the evidence establishes

- **Auer et al. · Jun 2019** · [Theorem 1, p. 3](<https://proceedings.mlr.press/v99/auer19a/auer19a.pdf#page=3>) — ADSWITCH achieves optimal expected regret up to logarithms without knowing the number of distribution changes in a standard switching bandit with immediate rewards.
- **Vernade et al. · Jul 2020** · [Theorem 2, p. 5](<https://proceedings.mlr.press/v119/vernade20b/vernade20b.pdf#page=5>) — With a window tuned from the positive switch count, sliding-window signal estimation and global reward estimation give a high-probability bound of order T to the two-thirds times (Γ_TKS) to the one-third, plus SD and a square-root term, up to logarithms.
- **Vernade et al. · Jul 2020** · [Proposition 1, p. 5](<https://proceedings.mlr.press/v119/vernade20b/vernade20b.pdf#page=5>) — For learners ignoring the intermediate signals, an instance can force a penalty proportional to delay times the number of stationary segments, in addition to the usual switching-bandit regret, capped by the horizon.
- **Esposito et al. · Jul 2023** · [Theorem 4.4 and fixed-delay specialization on p. 6, Section 7 on p. 9, p. 5](<https://proceedings.mlr.press/v202/esposito23a/esposito23a.pdf#page=5>) — For oblivious action-to-state mappings and fixed stochastic state-to-loss laws, MetaAdaBIO has high-probability static regret of order √(KT)+min{√S(√T+D),√(DT)} up to logarithms when every feedback delay is D. The switching comparator is an explicit subsequent direction.

If the reward law can change arbitrarily even given the signal, the delayed outcomes may convey little information about the current regime.

## Source

Claire Vernade, András György, Timothy A. Mann · [Non-Stationary Delayed Bandits with Intermediate Observations](<https://proceedings.mlr.press/v119/vernade20b/vernade20b.pdf#page=6>) · ICML 2020 · Section 4.3, conjecture before Section 5, p. 6.

[Original formulation · June 2020 preprint, p. 6](<https://arxiv.org/pdf/2006.02119v1#page=6>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-325) · [All questions](../../../README.md)
