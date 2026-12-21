# How do more choices affect regret for a person and an assistant learning together?

FRL-257 · Revision 1 · Open question · Posed 9 Jul 2026 · [FrontierRL](https://frontierrltheory.com/questions/frl-257.html)

Learning theory › Decentralized assistance regret · Repeated private preferences · Approximate cumulative regret

An informed player chooses an action that both earns reward and signals its private preference. How do the sizes of the two players’ action sets affect the cost of learning to use that signal?

## Formulation

Nature fixes T private preferences from a set of size N before play. In each round the human sees the preference and picks one of M_H≥2 actions. The assistant sees that action and responds with one of M_A actions. A fixed payoff table gives both agents the same reward in [0,1]. The human can evaluate every action pair at its observed preference. The assistant sees only the played actions and their reward. As in Theorem 4.2, the agents may share a decoder and an independent uniform flag of ⌈2 log(T)/log(M_H)⌉ human-action symbols. All in-game signals use ordinary human actions. Let OPT_T be the best hindsight reward of fixed maps from preference to human action and from human action to assistant action. Let r_t be the earned reward.

$$
\sup_{r,\,\theta_{1:T}}\mathbb{E}\!\left[(1-e^{-1})\operatorname{OPT}_T-\sum_{t=1}^T r_t\right]
$$

Among pairs with a uniform polynomial runtime bound in N, M_H, M_A and T, what is the sharp dependence of the worst-case expected regret on M_H and M_A? The expectation includes all shared and private randomness. This version of the authors’ question fixes the (1−1/e) benchmark and the pre-game synchronization protocol of Theorem 4.2. The preference sequence remains oblivious.

## What the evidence establishes

- **Ananthakrishnan et al. · 9 Jul 2026** · [Theorem 4.2 and Appendix D.9, pp. 25–26, p. 5](<https://arxiv.org/pdf/2607.08012v1#page=5>) — With a common decoder and a shared random signaling string, the paper bounds expected approximate regret by order M_A M_H √T plus M_H √(M_H M_A T) log(M_A T) log T.
- **Ananthakrishnan et al. · 9 Jul 2026** · [Theorem 4.1, p. 5](<https://arxiv.org/pdf/2607.08012v1#page=5>) — Without that initial synchronization, the bound has a leading T to the three-quarters term with action factor M_H to the five-quarters times M_A to the three-quarters, plus M_A M_H √T and logarithmic factors.
- **Ananthakrishnan et al. · 9 Jul 2026** · [Proposition 5.1 and its proof on p. 22, p. 7](<https://arxiv.org/pdf/2607.08012v1#page=7>) — A centralized decision maker with the source’s full-information access achieves order M_H √(T log M_A) expected approximate regret.
- **Kao et al. · Mar 2022** · [Theorem 1, p. 8](<https://proceedings.mlr.press/v167/kao22a/kao22a.pdf#page=8>) — Two sequentially acting cooperative players attain square-root dependence on the product of action counts in the stochastic bandit setting with rewards depending only on the two actions.

Giving the assistant the current preference or a separate message channel changes the information available to the learners.

## Source

Nivasini Ananthakrishnan, Mark Bedaywi, Michael I. Jordan, Stuart Russell, Nika Haghtalab · [Provably Optimal Learning Algorithms for Assistance Games](<https://arxiv.org/pdf/2607.08012v1#page=10>) · arXiv 2607.08012v1 · Section 7, Limitations and Extensions, first question, p. 10.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-257) · [All questions](../../../README.md)
