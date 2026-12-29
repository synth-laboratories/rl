# FRL-635 · What can a regression oracle tell you?

You know all the possible contexts. Each round you see one and choose between two actions. One of $N$ rules gives the better action everywhere. You can ask for the rule that best fits **any** weighted data set, including one covering every possible context. You even receive its complete table. Can a polynomial number of these fits replace an online predictor?

The [manuscript](manuscript.md) proposes a negative answer. The question becomes especially interesting when the possible contexts are known but their order and repetition counts are unknown.

## Two prices for the same prediction task

Let $D$ be the number of possible contexts, $T$ the number of plays and $G=\log_2 N$. Suppose the better action has mean $(1+\Delta)/2$ and the other has mean $(1-\Delta)/2$ everywhere. For a class given in full the proposed worst-case expected regret has order
$$
 \min\{T\Delta,G/\Delta\}.
$$
With access only through regression fits the proposed order under the size and call conditions in (20) with $Q\ge T$ is
$$
 \min\{T\Delta,\sqrt{DG}/\Delta\}.
$$
The upper bound uses one fit per round. The lower bound allows arbitrary linear objectives on the sign rules and complete replies, even before play.

For example, take $D=T$, $G=\lfloor\sqrt T\rfloor$ and $\Delta=T^{-1/8}$. Reading the whole class gives order $T^{5/8}$. A polynomial number of fits gives order $T^{7/8}$. The rate in the question lies between them at $T^{3/4}$ up to powers of $\log T$. Corollary 8 also gives a separation with $G$ only polylogarithmic in $T$ on a larger polynomial pool.

## When one reward is rare

Theorem 9 allows a different pair of possible means at each context, shared across rules up to which action is better. If one action has mean zero and the other has mean $\Delta$, the two orders become $\min\{T\Delta,G\}$ and $\min\{T\Delta,\sqrt{DG}\}$. A positive reward then identifies the better action. The proof uses a signed observation that changes the scores only rarely near either endpoint of the reward interval.

## Counting the fits

Theorem 11 gives a separate result on much larger finite pools. Even without reward noise, some instances require a number of calls proportional to the number of rules for sublinear regret. When $N\ge2T$ and $\log N=o(T)$ the scale suffices by partitioning the class at coordinates where two returned rules differ. These are call counts. Writing one dense query may be expensive.

The [exercise](exercise.md) asks how much one missing candidate matters. See the [formal scope](review/scope.md) and [prior work](review/literature.md) for the finite checks and the earlier results that motivate the construction. The full regret comparisons are manuscript arguments. Human review and priority are pending.
