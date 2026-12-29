# Which policy plays the last comparison?

In Nash learning from human feedback, one response need not be best against every rival. A useful policy makes it hard for **any** response to win against a fresh sample. The question asks about the policy actually used in the final round. Returning a uniform average of all the earlier policies would change that test.

## The rate is attainable

With $A$ responses and $T$ comparisons, the expected advantage of the best challenger over a fair coin can be reduced to order $\sqrt{A/T}$ up to logarithms. This holds even when some responses have zero probability at every equilibrium. The lower bound is already visible when just one response wins slightly more often than all the others.

[Zhang’s matrix-game guarantee](https://arxiv.org/pdf/2609.34656v1#page=7) already gives this rate by a short reduction. Draw two responses independently from a mixture of the game's two strategies. When they come from opposite components, feed their oriented comparison to the game algorithm. This happens half the time.

## One update for every duel

The proposed direct algorithm keeps two vectors. It samples **both** responses from its current policy. The auxiliary vector records which responses look promising. A correction for unequal sampling probabilities controls the effect of rare observations. The policy moves toward the auxiliary vector in small steps.

The proof allows each update to round upward on a prescribed grid. The default algorithm uses $O(A\log(2+AT))$ bits, can keep going without a horizon and has a bound valid at all rounds on a single event.

## How small can the policy be?

A second argument counts how many different policies a learner must be able to produce. Some preferences force a successful policy to reveal a hidden vector. This gives matching bounds up to constants for description length across two precision regimes. At sufficiently high precision, the streaming algorithm also matches the bit lower bound in order. Describing a policy and finding it from comparisons can require different resources.

The result concerns a fixed table of preferences and observed response identities. Human review and priority are pending.
