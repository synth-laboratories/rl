# Can a single-trajectory actor-critic learn at the inverse-linear policy update rate?

FRL-445 · Revision 1 · Open question · Posed 21 Oct 2021 · [FrontierRL](https://frontierrltheory.com/questions/frl-445.html)

Optimization › Natural actor-critic · Continuing trajectory · Actor update rate

Exact natural policy gradient can improve the average value at an inverse-linear rate in actor updates. With a critic trained from one continuing trajectory, the same large actor step must also preserve exploration.

## Formulation

In the finite γ-discounted linear-feature MDP of Hu, Ji and Telgarsky, rewards lie in [0,1], state vectors s have Euclidean norm in [1/2,1], and actions a are coordinate vectors. Assume their linear MDP setting and additionally that every stationary policy has an exact compatible action-value representation Q^π(s,a)=sᵀU^πa. Let π* be uniform over optimal actions at each state and assume its chain is irreducible and aperiodic. Run Algorithm 1 from W₀=0 and any initial state. For policy πᵢ=softmax(sᵀWᵢ), continue the same trajectory using the unprojected TD(0) recursion Uᵢ,j+1=Uᵢ,j+η sᵢ,j[rᵢ,j+γ sᵢ,j+1ᵀUᵢ,jaᵢ,j+1−sᵢ,jᵀUᵢ,jaᵢ,j]aᵢ,jᵀ from Uᵢ,0=0. Let Ūᵢ average the first N critic iterates (j=0,…,N−1). Carry the last state-action-reward triple into the next block as in Algorithm 1 and set Wᵢ+1=Wᵢ+Ūᵢ, using unit actor step throughout. There is no trajectory reset or explicit exploration.

$$
\max_{s\in S,\,i\le T}\left[K_{d_*^s}(\pi^*,\pi_i)+(1-\gamma)\sum_{j<i}(V^*(s)-V^{\pi_j}(s))\right]=O_M(1)
$$

Here K is the KL divergence from π* to πᵢ weighted by the normalized discounted-state visitation d*ˢ under π* from s. For every fixed eligible MDP and feature map, can the displayed bound hold with probability at least 1−T^(−1/8) for all integer budgets T≥2, with N bounded by a polynomial in T and a suitable critic step η chosen before training? The constants may depend on the fixed MDP and feature map. This is the unit-actor-step version of Theorem 1.4. It retains implicit coverage and implies an inverse-linear average value gap in actor updates. The polynomial critic budget and explicit Q compatibility are editorial restrictions.

## What the evidence establishes

- **Hu et al. · 13 Mar 2022** · [Theorem 1.4 and Remark 1.5, p. 4](<https://arxiv.org/pdf/2110.11280v2#page=4>) — Theorem 1.4 obtains the simultaneous KL-path and cumulative value-loss bound using actor steps of order T^(−13/16)(log T)^(−1/4) and critic blocks of order T² log T. The confidence is 1−T^(−1/8).
- **Hu et al. · 13 Mar 2022** · [Lemma 2.1(2), Remark 2.2(1), p. 9](<https://arxiv.org/pdf/2110.11280v2#page=9>) — The refined deterministic actor inequality would permit a unit step if uniform critic errors could be controlled. The supplied TD analysis gives a weaker kind of error control.
- **Li & Lan · 21 Mar 2023** · [Proposition 5.4, with Assumption 1 on p. 5, p. 26](<https://arxiv.org/pdf/2303.04386v2#page=26>) — The tabular KL mirror-descent variant uses a truncated Monte Carlo critic and mixing assumptions. It gives a best-iterate high-probability sample bound with leading accuracy exponent two, plus a subpolynomial factor at fixed confidence, using a shrinking actor stepsize. It does not analyze the stipulated unit-step TD update.

A uniform state-action sampling oracle, extra exploration or a truncated Monte Carlo critic would change the update and coverage problem.

## Source

Yuzheng Hu, Ziwei Ji, Matus Telgarsky · [Actor-critic is implicitly biased towards high entropy optimal policies](<https://arxiv.org/pdf/2110.11280v2#page=9>) · arXiv 2110.11280v2 · Lemma 2.1(2), Remark 2.2(1), p. 9.

[Original formulation · 2021 preprint, p. 8](<https://arxiv.org/pdf/2110.11280v1#page=8>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-445) · [All questions](../../../README.md)
