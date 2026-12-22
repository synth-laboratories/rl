# Does two-player bandit coordination require a square-root logarithm?

FRL-472 · Revision 1 · Conjecture · Posed 14 Feb 2020 · [FrontierRL](https://frontierrltheory.com/questions/frl-472.html)

Learning theory › Multiplayer bandits · Stochastic, shared seed · Minimax regret

Two cooperating players see separate local losses and can coordinate using shared random choices. Their known regret bound contains an extra square-root logarithm compared to centralized learning.

## Formulation

Two labeled players simultaneously choose from three arms in each of T synchronous rounds. Each underlying arm loss is an independent Bernoulli sample with unknown mean p_i in [0,1], independent across arms and rounds. When both players choose the same arm they each suffer and observe loss one. Otherwise each suffers and observes its chosen arm loss. Each policy knows T, uses its own past actions and actual losses, and may use shared randomness independent of the underlying losses, as well as private randomness. No direct messages are available. Let R_T(π,p) be expected total loss minus T times the sum of the two smallest means. The infimum includes strategies intentionally causing collisions.

$$
\inf_{\pi}\sup_{p\in[0,1]^3}R_T(\pi,p)=\Theta\!\bigl(\sqrt{T\log T}\bigr)
$$

The upper bound holds. Is there a universal constant giving the matching minimax lower bound for every local strategy, even when observed collision losses can convey information? The loss-mean vector in the minimax supremum may depend on T.

## What the evidence establishes

- **Bubeck & Budzinski · Jul 2020** · [Theorem 1, p. 2](<https://proceedings.mlr.press/v125/bubeck20a/bubeck20a.pdf#page=2>) — Shared randomness gives the conjectured upper bound and also makes the probability of any collision at most 1/T.
- **Bubeck & Budzinski · Jul 2020** · [Theorem 2, p. 3](<https://proceedings.mlr.press/v125/bubeck20a/bubeck20a.pdf#page=3>) — A matching lower bound holds when each player sees its own independent full loss vector each round, regardless of the other player’s action, even though collisions still incur loss.
- **Liu & Sellke · 6 Jun 2022** · [Theorem 1 and Theorem 2 on p. 4, p. 3](<https://arxiv.org/pdf/2202.09653v2#page=3>) — Subsequent lower and upper bounds characterize gap-dependent tradeoffs up to logarithmic factors under feedback unaffected by collisions, which prevents implicit signaling.
- **Gan · 12 Nov 2026** · [Theorem 1, p. 4](<https://arxiv.org/pdf/2610.05688v3#page=4>) — The newer adversarial reward-only guarantee uses private randomness. For two players and three arms its square-root time bound retains a squared logarithm, leaving the sharper stochastic lower-bound question intact.

The modified full-information model reveals an independent loss vector to each player even in a collision, preventing signals through observed collision losses.

## Source

Sébastien Bubeck, Thomas Budzinski · [Coordination without communication: optimal regret in two players multi-armed bandits](<https://proceedings.mlr.press/v125/bubeck20a/bubeck20a.pdf#page=3>) · COLT 2020 · Abstract and Section 1.2, after Theorem 2, p. 3.

[Original formulation · February 2020 preprint, p. 1](<https://arxiv.org/pdf/2002.07596v1#page=1>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-472) · [All questions](../../../README.md)
