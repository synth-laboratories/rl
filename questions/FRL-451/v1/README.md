# Which hidden transition probabilities can optimal observation-goal policies reveal?

FRL-451 · Revision 1 · Open question · Posed 3 Feb 2026 · [FrontierRL](https://frontierrltheory.com/questions/frl-451.html)

Partial observability › World model recovery · Communicating tabular POMDP · Latent transition identifiability

An agent can be asked to achieve complex goals stated entirely in terms of observations and actions. Which probabilities in its hidden dynamics are then identifiable from its decisions?

## Formulation

Fix finite nonempty labeled S,O,A, |A|≥2. Unknown stationary transition kernel P has a strongly connected union of positive action edges. The examiner knows Ω(o|s), which draws each observation from the current hidden state before the action. A goal is a finite disjunction of finite test sequences. For V⊆O×A a test checks membership in V of the current or next pair, or waits for the first matching pair (including the current one). Continue at the matched position; waiting forever fails. Goals have no time penalty. A supplied randomized goal-conditioned observation-history policy π attains the supremum success probability over all such policies for every goal g and every initial hidden state, using the same π for all starts. An exact oracle gives π(·|h,g) at every finite observation–action history ending in an observation.

$$
I_{\pi,\Omega}=\{(s,a,s'):P'(s'\mid s,a)\text{ is constant over }P'\in\mathcal C_{\pi,\Omega}\}
$$

Give a necessary-and-sufficient structural criterion for membership in I_{π,Ω} using the sensor and the action oracle. C_{π,Ω} is the nonempty class of all communicating stationary transition kernels on the same labeled sets for which the same oracle π with sensor Ω is optimal for every goal from every initial hidden state. The criterion must go beyond restating this compatibility definition. A policy is supplied only when the simultaneous optimality promise holds. All syntactic histories may be queried, with no separate optimality requirement at unreachable histories. A known sensor, fixed labels and exact point identification specify an editorial specialization of the author’s question. No finite-query bound is required.

## What the evidence establishes

- **Richens et al. · 20 Oct 2025** · [Theorem 1; limitations on p. 7, p. 4](<https://arxiv.org/pdf/2506.01622v5#page=4>) — For finite communicating fully observed systems, deterministic goal-conditioned policies with a uniform success guarantee yield transition estimates whose error tends to zero as the allowed goal depth grows.
- **Cifuentes · 3 Feb 2026** · [Theorem 3; observation-goal limitation on p. 15, p. 12](<https://arxiv.org/pdf/2602.03146v1#page=12>) — Theorem 3 extends the transition estimation result to stochastic observation-history policies with sufficiently strong goal competence, provided goals name the actual hidden states. The author points out that a completely uninformative sensor obstructs recovery when goals name observations.
- **Nayebi · 28 Jun 2026** · [Theorems 3–4; interface on p. 5, p. 7](<https://arxiv.org/pdf/2603.02491v3#page=7>) — A report bit separate from environment actions, prescribed action strings and comparisons with independent threshold lotteries permit recovery of future-observation probabilities and, with linearity and conditioning assumptions, predictive-state operators. These guarantees use additional queries and do not classify labeled latent entries from the temporal-goal policy alone.
- **Batra · 7 Aug 2026** · [Theorem 3.4; Corollary 4.3 on p. 9, p. 5](<https://arxiv.org/pdf/2608.07301v1#page=5>) — For fully observed discounted MDPs, all optimal-action sets under state-action rewards characterize a family of equivalent kernels. Allowing rewards on successor states identifies every transition row when every state has two or more actions. Those are distinct reward and observability assumptions from the temporal-goal action oracle.

Giving the examiner success probabilities or an extra report action, making goals refer to hidden states, or assuming approximate optimality would change the recovery problem.

## Source

Santiago Cifuentes · [General Agents Contain World Models, even under Partial Observability and Stochasticity](<https://arxiv.org/pdf/2602.03146v1#page=15>) · arXiv 2602.03146v1 · Section 4.2, discussion following Theorem 3, p. 15.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-451) · [All questions](../../../README.md)
