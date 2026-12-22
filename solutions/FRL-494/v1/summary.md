# Can hybrid imitation retain the sample guarantee of behavior cloning?

**No.** When a learner picks a fresh policy at every step, it can lose at least a quarter of the reward even as both its training budgets grow. Picking one policy for the whole episode can make that loss tend to zero, with exactly the same training data and weights.

The [question](../../../questions/FRL-494/v1) concerns Li and Zhang's WARM-STAGGER. The proposed bound would make the loss shrink like the logarithm of the number of policies divided by the number of demonstrations. The example below has only four times as many alternatives as demonstrations.

## One policy fails in each room

Start in one of $4n$ rooms, chosen uniformly. There are $8n$ moves. Each safe move pays $1/(8n)$ and leaves the player in place. A mistake pays nothing and ends all future reward. The player keeps what they earned earlier. The expert always plays safe and earns one.

The learner has the expert and one alternative for each room. Each alternative makes a mistake only in its own room. A demonstration repeats the same safe action in the same room. It rules out one alternative, however long the demonstration lasts.

After $n$ demonstrations and $n$ interactive rounds with one expert label each, at least $2n$ alternatives still agree with every label. All survivors have equal weight. This holds even if the labels are chosen as helpfully as possible.

## What the draw changes

In at least half the rooms, the bad alternative is still available. It has probability at least $1/(4n+1)$ on every draw there. In each such room, the learner can expect at most $4n$ safe moves, half the episode.

| How often the learner picks a policy | Expected loss on this family |
| --- | --- |
| Every move, as in WARM-STAGGER | At least $1/4$ |
| Once for the whole episode | At most $1/(4n)$ |

A single chosen alternative is dangerous in only one room. With repeated draws the player can meet many different alternatives in one episode. At $n=100$, the bounds are 25% and 0.25% of the available reward.

[Lean checks](review/scope.md) this comparison for every training history. The [written proof](manuscript.md) also gives matching worst-case bounds up to constants when the interactive budget is at most the demonstration budget. It counts how many different alternatives an episode can use.
