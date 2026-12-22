# Can adversarially robust bandits attain the exact stochastic small-gap regret constant?

FRL-429 · Revision 1 · Open question · Posed 19 Jul 2018 · [FrontierRL](https://frontierrltheory.com/questions/frl-429.html)

Exploration › Robust exploration · Stochastic and adversarial bandits · Small-gap regret coefficient

One policy can now attain logarithmic regret on stochastic bandits and minimax square-root regret on adversarial ones. The stochastic leading coefficient near a tie remains larger than the information lower bound in the available analysis.

## Formulation

A learner selects one of K≥2 arms each round and observes only its loss in [0,1]. The loss vector is either drawn i.i.d. from an unknown law or selected by an adaptive adversary using past actions and its own randomization before the current draw. Let R(T) be the maximum over fixed arms of expected cumulative learner loss minus that arm’s loss. Seek an anytime policy, unaware of the regime, with R(T)≤C√(KT) for all adaptive adversaries and a universal C, and R(T)=O(log T) on every fixed i.i.d. instance with a unique best arm. For the sharp benchmark use independent Bernoulli losses with means 1/2+Δᵢ, where exactly one Δᵢ is zero and all others are in (0,1/2].

$$
\limsup_{\|\Delta\|\to 0}\frac{\limsup_{T\to\infty}R_T/\log T}{\sum_{i:\Delta_i>0}1/\Delta_i}\leq\frac12
$$

Does one such family of policies for K≥2 attain the displayed coefficient for every fixed K, uniformly over orientations and positive gaps tending to zero? The inner horizon limit is taken at each fixed instance before the outer limsup as the gap vector vanishes. Lai–Robbins gives the converse small-gap coefficient 1/2. Using a universal minimax-order adversarial bound specifies the robustness criterion, without fixing its numerical constant. This selects the stochastic-upper-bound route of the source’s question. The source also asks about stronger lower bounds in the more general self-bounding regime.

## What the evidence establishes

- **Zimmert & Seldin · 2 Mar 2022** · [Theorem 1 and discussion, pp. 9–11, p. 10](<https://arxiv.org/pdf/1807.07623v6#page=10>) — Tsallis-INF has an adversarial square-root leading bound, and reduced-variance estimates give a normalized stochastic small-gap upper coefficient of 1 compared with the lower coefficient 1/2. The stated reduced-variance adverse bound also has an additive K log T term.
- **Masoudian & Seldin · Aug 2021** · [Theorem 3, equation (6), p. 6](<https://proceedings.mlr.press/v134/masoudian21a/masoudian21a.pdf#page=6>) — A refined analysis improves the time-and-gap dependence and corruption term for Tsallis-INF. Its regret bound still yields normalized small-gap upper coefficient 1 in the iterated stochastic limit.
- **Ito et al. · 14 Jun 2022** · [Theorem 1; Section 6 on p. 13, p. 3](<https://arxiv.org/pdf/2206.06810v1#page=3>) — The variance-adaptive theorem replaces the leading term by 4 times arm variance divided by the gap with logarithmic-in-gap terms. Its worst-case adversarial bound has a square-root logarithm factor; it repeats the factor-two stochastic challenge.
- **Zhang · 29 Oct 2026** · [Theorem 4.1; Theorem 3.1 on page 6, p. 8](<https://arxiv.org/pdf/2610.39457v1#page=8>) — A first-order adversarial bound of order √(K L*)+K is achieved alongside logarithmic stochastic gap-dependent regret. The latter theorem is an order bound and does not establish the sharp leading coefficient.

The stronger expected regret against the realized hindsight-best arm under an adaptive adversary is a different criterion, with an established impossibility for simultaneous logarithmic stochastic regret.

## Source

Julian Zimmert, Yevgeny Seldin · [Tsallis-INF: An Optimal Algorithm for Stochastic and Adversarial Bandits](<https://arxiv.org/pdf/1807.07623v6#page=11>) · arXiv 1807.07623v6 · Section 4.1, discussion after Theorem 1, pp. 10–11; Section 9 on p. 30, p. 11.

[Original formulation · 19 July 2018 preprint, p. 11](<https://arxiv.org/pdf/1807.07623v1#page=11>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-429) · [All questions](../../../README.md)
