# Do independent arm means rule out open-ended learning?

FRL-507 · Revision 1 · Conjecture · Posed 6 Jun 2026 · [FrontierRL](https://frontierrltheory.com/questions/frl-507.html)

Exploration › Information-theoretic bandits · Countably many independent arms · Average bit-equivalent of expected reward

Each pull of a bandit arm tells the learner about one option among infinitely many. If the options are independent, does that limit how quickly the information needed to match the learner’s rewards can grow?

## Formulation

Arms are indexed by the natural numbers. Draw their integrable real means θ = (θₐ) once from a known product prior. The marginal laws may differ. Playing arm a gives a scalar reward with conditional mean θₐ. Its law depends only on a and θₐ, with fresh independent noise. A fixed policy π uses past actions, rewards and independent randomization. Require finite absolute first moments for its rewards at every round, with no bound shared by all arms. For a real reward level ρ, write b(ρ) for the infimum of the mutual information in nats between θ and an arm A over all joint laws with this prior marginal, E|θ_A| finite and E[θ_A] ≥ ρ. These choices of A may depend directly on θ. Set the infimum of the empty set to infinity.

$$
\forall\pi,\quad\liminf_{T\to\infty}\frac{B_T(\pi)}{T}=0,\qquad B_T(\pi)=\frac{1}{T}\sum_{t=0}^{T-1} b\!\left(\mathbb E_\pi R_{t+1}\right).
$$

Does the displayed statement hold in every such environment? Rₜ₊₁ is the reward from action Aₜ. Expectations include the prior, the policy randomness and the observation noise. B_T is the average of the authors’ bit-equivalents for the expected rewards at individual rounds. It asks how much information choosing an arm at each level of performance requires. The agent may have observed much more. Xu, Zhu and Van Roy conjecture that independence suffices to rule out an eventual positive linear lower bound on this average.

## What the evidence establishes

- **Arumugam & Roy · Jul 2021** · [Section 4.2, rate-distortion loss, p. 4](<https://proceedings.mlr.press/v139/arumugam21a/arumugam21a.pdf#page=4>) — Rate-distortion learning adapts the target action as the agent acquires observations, with a trade-off between mutual information and expected squared reward loss. Its regret guarantees concern a different performance criterion.
- **Russo & Roy · 14 Mar 2022** · [Appendix B.1, Lemma B.1, with Eq. (7) on p. 9 and Theorems 4–5 on p. 14, p. 18](<https://web.stanford.edu/~bvr/pubs/satisficingMOOR.pdf#page=18>) — For independent arms with a common prior, the first arm meeting a fixed threshold has information cost at most 1 + log(1/δ), where δ is the positive chance of clearing that threshold. The associated guarantees concern discounted satisficing regret.
- **Gallego & Segev · 14 Oct 2022** · [Theorems 1.2–1.3 (PDF pp. 8–9), p. 8](<https://arxiv.org/pdf/2210.07556v1#page=8>) — For finite collections of independent nonnegative random variables, the expected maximum attained by adaptive probing is at most twice the best fixed-set expected maximum, with a stronger constant in the continuous case. This concerns a multiplicative reward comparison.
- **Gallego & Segev · 13 Mar 2025** · [Theorems 2 and 3, pp. 8–9, p. 8](<https://link.springer.com/content/pdf/10.1007/s10107-025-02211-6.pdf#page=8>) — The journal version extends the reward comparison to a sum of top values. A fixed subset achieves at least half the adaptive optimum for general nonnegative laws. A constant fraction of reward can require less information than matching it exactly.
- **Xu et al. · 6 Jun 2026** · [Theorems 8 and 9, with the proof in Appendix A.2, p. 14, p. 5](<https://arxiv.org/pdf/2606.08369v1#page=5>) — A finite action set bounds the average bit-equivalent by the logarithm of its size. For infinitely many independent and identically distributed arm means, the authors bound the average by log T. Their proof uses exchangeability when the agent tries a new arm.
- **Xu et al. · 6 Jun 2026** · [Appendix B, Theorem 21, with the linear example in Section 4, p. 6, p. 20](<https://arxiv.org/pdf/2606.08369v1#page=20>) — A logistic bandit can support open-ended learning even with bounded rewards. Its actions combine shared Gaussian coordinates. The underlying coordinates are independent, but different actions can have dependent means.

We specify ordinary bandit feedback and finite first moments for both the policy rewards and the comparator means. These are editorial restrictions. The paper’s general reward model does not explicitly require the whole observation law to depend only on the chosen arm’s mean. A common logarithmic bound, convergence of the displayed ratio, or a bound uniform over policies chosen separately for each horizon would strengthen the question.

## Source

Wanqiao Xu, Yifan Zhu, Benjamin Van Roy · [An Information-Theoretic Definition for Open-Ended Learning](<https://arxiv.org/pdf/2606.08369v1#page=6>) · arXiv 2606.08369v1 · Section 3.2, paragraph following Theorem 9, p. 6.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-507) · [All questions](../../../README.md)
