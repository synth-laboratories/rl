# FRL-631 · Can a policy avoid the test?

A fair bit appears. A player guesses the bit **after seeing it**. A wrong guess triggers a report about the hidden state and ends the chance of earning a reward. A correct guess lets the game continue. Any guess fixed in advance gives a report half of the time. A player who wants the reward can avoid every report.

This timing is the difference between the two results in the [proposed solution](manuscript.md). Both concern systems whose predictions have low linear dimension. Their update matrices may contain negative entries.

## When every policy sees the evidence

Suppose that, under any given policy, differences between distributions of future play show up within the next $m$ observations, up to a fixed factor. A learner can then work with short windows of observations and actions. It predicts the next few observations in two ways. It can keep the current window or take one step and start again with the shifted window. If the predictions disagree, the learner knows which experiment to try next.

The proposed bound is quasipolynomial for fixed $m$ and fixed visibility factor. It uses only new episodes. The learned model approximates the distribution of the entire trajectory under every policy. Dynamic programming then gives a policy for additive observation and action rewards. At $m=1$ the usual bounded prediction operator gives the required visibility.

## When each fixed action works

At $m=2$ a guarantee for each fixed intervening action leaves out the player who chooses a response to the observation. The paper constructs a four-action game of the kind above. Even with a known model, deciding between two ranges of optimal reward separated by a constant is PSPACE-hard. An efficient general learner with executable policies would give randomized quasipolynomial algorithms for PSPACE.

One could always use the history as a latent state. In this example every exact positive realization needs exponentially many states, even though the predictive matrices are small. The lower bound on the number of states does not apply to approximate realizations.

The [exercise](exercise.md) isolates the timing issue. The [formal scope](review/scope.md) describes the finite checks, and the [literature comparison](review/literature.md) distinguishes the results from earlier work on filtering, learning and planning. Human review and priority are pending.
