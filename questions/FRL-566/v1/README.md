# Can five feedback batches force a regret penalty with exponent 7/4?

FRL-566 · Revision 1 · Open question · Adapted from the formulation of 12 Nov 2026 · [FrontierRL](https://frontierrltheory.com/questions/frl-566.html)

Exploration › Stochastic bandits · Externally fixed batches · Gap-dependent regret

A player can plan every pull in a batch but must wait until the end to see the rewards. Can an external schedule of at most five batches force regret to grow as the batch parameter raised to the power 7/4, even if the player knows the schedule?

## Formulation

There are N arms with unknown stationary reward laws on [0,1]. Each pull gives an independent reward. A deterministic schedule of B positive integer batch lengths b₁,…,b_B summing to T is announced before play. Before each batch the learner chooses its whole sequence of pulls using earlier observations and private randomness. Arms may vary within the batch. At its end the learner receives each reward with its originating pull. For mean μᵢ write Δᵢ=maxⱼμⱼ−μᵢ and assume at least one gap is positive. R_T is the expected sum of the gaps of all chosen arms. The parameter α measures a batch’s length relative to the feedback available when it starts.

$$
\alpha=\max\left\{b_1,\max_{2\le j\le B}\frac{b_j}{\sum_{\ell<j}b_\ell}\right\},\qquad R_T\ge c\,\alpha^{7/4}\sum_{i:\Delta_i>0}\frac{1}{\Delta_i}.
$$

Does a positive universal constant c exist such that for every randomized learner and every a₀≥2 one can choose a schedule with 2≤B≤5 and α≥a₀, an arm count 2≤N≤α² and reward laws satisfying the displayed lower bound? The hard instance may depend on the learner and scale. The learner has no computational restriction.

## What the evidence establishes

- **Qiao & Wu · 12 Nov 2026** · [Theorem 1 and Proposition 1, with Appendix C.1, pp. 20–23, p. 4](<https://arxiv.org/pdf/2611.17500v1#page=4>) — The gap-dependent upper bound is of order α² log(NT) times the sum of inverse positive gaps, capped at T. Proposition 1 establishes a lower bound linear in α under its schedule condition.
- **Qiao & Wu · 12 Nov 2026** · [Theorem 4, with Appendix C.2, pp. 23–26, p. 5](<https://arxiv.org/pdf/2611.17500v1#page=5>) — A family with three batches gives an actual expected-regret lower bound of order α^(3/2) times the same instance complexity.
- **Qiao & Wu · 12 Nov 2026** · [Appendix C.3, Proposition 4, pp. 26–27, p. 26](<https://arxiv.org/pdf/2611.17500v1#page=26>) — The factor α^(7/4) occurs in an inequality comparing numerical sequences of batch lengths and active-set sizes. The proposition does not supply a realizable reward instance with that regret.
- **Gao et al. · Dec 2019** · [Theorems 1–2, pp. 2–3, and Lemma 2, p. 7, p. 2](<https://proceedings.neurips.cc/paper_files/paper/2019/file/20f07591c6fcb220ffe637cda29bb3f6-Paper.pdf#page=2>) — The static-grid lower bounds and designed-grid guarantees treat the number of batches and minimum gap. Qiao and Wu cite and extend this testing approach for their relative-growth index.

Qiao and Wu ask for the exponent 7/4 on a realizable instance. We adapt their question by limiting the number of batches and arms as in their examples. This gives T≤α(1+α)⁴ and rules out obtaining the power of α solely through an exponentially long horizon.

## Source

Mingda Qiao, Kerui Wu · [Adversarially Batched Online Learning](<https://arxiv.org/pdf/2611.17500v1#page=15>) · arXiv 2611.17500v1 · Appendix A, Discussion, p. 15, first paragraph. Section 1.1, pp. 2–3, sets the protocol. Definition 1, p. 4, defines the batch parameter., p. 15.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-566) · [All questions](../../../README.md)
