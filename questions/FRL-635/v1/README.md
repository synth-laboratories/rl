# Can an offline least-squares regression oracle achieve optimal contextual bandit regret under adversarial contexts?

FRL-635 · Revision 1 · Open question · Adapted from the formulation of 12 Feb 2020 · [FrontierRL](https://frontierrltheory.com/questions/frl-635.html)

Learning theory › Contextual bandits · Adversarial contexts with ERM oracle · Oracle-efficient regret

Under realizability, FALCON achieves optimal Õ(√(KT log |F|)) contextual bandit regret using only an offline least-squares oracle when contexts are i.i.d., whereas SquareCB handles adversarial contexts only via a stronger online regression oracle. Does an offline regression oracle suffice against adversarial contexts?

## Formulation

Consider a K-armed contextual bandit over T rounds with context space X, finite regression class F of functions X×[K] to [0, 1], and realizable mean rewards E[r_t(a) | x_t, H_{t−1}] = f^*(x_t, a) for some f^* in F. The context sequence x_1, …, x_T is chosen by an oblivious (or adaptive) adversary. The learner interacts with F solely via polynomially many calls to an offline weighted least-squares ERM oracle returning argmin_{f in F} ∑_i w_i (f(x_i, a_i) − r_i)².

$$
\mathbb{E}\!\left[\sum_{t=1}^{T}\Bigl(\max_{a\in[K]} f^*(x_t, a) - f^*(x_t, a_t)\Bigr)\right] \le \widetilde{O}\!\left(\sqrt{K T \log|\mathcal{F}|}\right).
$$

Does there exist a black-box reduction making poly(T, K) calls exclusively to an offline least-squares regression oracle over F that attains Õ(√(KT log |F|)) regret against arbitrary adversarial context sequences, or does an oracle-complexity lower bound separate offline ERM from online regression oracles?

## What the evidence establishes

- **Foster & Rakhlin · 12 Feb 2020** · [Section 2.3, p. 8, and Section 5, p. 15, p. 15](<https://arxiv.org/pdf/2002.04926v1#page=15>) — Proves SquareCB reduces adversarial-context contextual bandits to an online regression oracle and leaves reducing adversarial contexts to an offline ERM oracle open.
- **Simchi-Levi & Xu · 28 Mar 2020** · [Section 1, pp. 1–3, and Section 2.3, p. 8, p. 8](<https://arxiv.org/pdf/2003.12699v1#page=8>) — Solves the offline regression oracle reduction under i.i.d. stochastic contexts via FALCON with Õ(√(KT log |F|)) regret, relying crucially on i.i.d. context distributions.
- **Foster et al. · 7 Oct 2020** · [Section 1.1.4, p. 8, and Section 2.6, p. 22, p. 8](<https://arxiv.org/pdf/2010.03104v1#page=8>) — Develops disagreement-based instance-dependent contextual bandit guarantees using offline oracles under stochastic contexts while noting adversarial context interplay as open.

Stochastic i.i.d. contexts are already solved by FALCON. Granting access to an online sequential square-loss regression oracle (whose complexity can far exceed log |F|) or to a context-distribution simulator falls outside the question.

## Source

Dylan J. Foster, Alexander Rakhlin · [Beyond UCB: Optimal and Efficient Contextual Bandits with Regression Oracles](<https://arxiv.org/pdf/2002.04926v1#page=15>) · arXiv 2002.04926v1 · Section 2.3, p. 8, and Section 5, p. 15.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-635) · [All questions](../../../README.md)
