# Can a value oracle keep square-root regret against adaptive contextual losses?

FRL-327 · Revision 1 · Open question · Posed 29 Oct 2023 · [FrontierRL](https://frontierrltheory.com/questions/frl-327.html)

Learning theory › Oracle efficient learning · Adversarial contextual bandits · Expected regret

A contextual bandit may face losses that adapt to its decisions. Can offline policy-value optimization yield the statistically optimal regret rate against such an opponent?

## Formulation

Fix T rounds, K≥2 actions and a finite class Π of N≥2 measurable policies mapping contexts to actions. Each context x_t is drawn independently from D, which the learner can also sample. After seeing x_t the learner selects a distribution q_t. The adversary chooses c_t in [0,1]^K knowing the past, x_t and q_t, before the learner samples A_t from q_t. Only c_t(A_t) is observed. The value oracle returns min_{π∈Π} Σ_i v_i(π(y_i)) on any finite dataset of contexts and real cost vectors. Put R_T = Σ_t q_t·c_t − min_{π∈Π} Σ_t c_t(π(x_t)). Supply log(2N) to the learner. Require polynomially many exact real-arithmetic operations, elementary random draws, oracle calls, query lengths, storage and auxiliary context draws in T, K and log(2N).

$$
\mathbb E[R_T]=\widetilde O(\sqrt{TK\log N})
$$

Can an algorithm meet the displayed expected regret bound uniformly over policy classes, context distributions and the specified adaptive adversary? The target allows logarithmic factors, matching the precision of the November 2026 advance. The exact-real resource-counting convention is adopted from that advance.

## What the evidence establishes

- **Banihashem et al. · Dec 2023** · [Theorem 7, p. 7](<https://proceedings.neurips.cc/paper_files/paper/2023/file/d54e440c92affd396117e161bbab5e78-Paper-Conference.pdf#page=7>) — The source obtains the horizon exponent two-thirds and action-count exponent one-third using at most K plus one oracle calls per round.
- **Buzaglo & Hazan · 5 Oct 2026** · [Theorem 3, p. 6](<https://arxiv.org/pdf/2609.33760v2#page=6>) — The authors obtain expected regret of order K to the two-thirds times T to the two-thirds up to logarithmic factors with K value-oracle calls per round, even without auxiliary context samples and against a nonanticipating adversary that knows the conditional action distribution.
- **Banihashem & Hajiaghayi · 12 Nov 2026** · [Theorem 1, and Lemma 4 on pages 4–5, p. 2](<https://arxiv.org/pdf/2611.17109v1#page=2>) — A November 2026 AI-assisted preprint claims expected regret of order √(KT log(2N)) times log(2KT) using a value oracle and auxiliary samples. The loss functions are fixed before play. Its publicly linked Lean main theorem likewise takes a fixed array of context-dependent losses.

If all rounds’ context-dependent loss functions are fixed before play, the November 2026 theorem gives the square-root rate up to logarithmic factors.

## Source

Kiarash Banihashem, MohammadTaghi Hajiaghayi, Suho Shin, Max Springer · [An Improved Relaxation for Oracle-Efficient Adversarial Contextual Bandits](<https://proceedings.neurips.cc/paper_files/paper/2023/file/d54e440c92affd396117e161bbab5e78-Paper-Conference.pdf#page=10>) · NeurIPS 2023 · Section 5, concluding open problem, with the protocol in Section 2.1, p. 10.

[Original formulation in the adaptive model · October 2023 preprint, p. 10](<https://arxiv.org/pdf/2310.19025v1#page=10>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-327) · [All questions](../../../README.md)
