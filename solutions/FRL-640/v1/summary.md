# How much evidence is enough to trust a policy?

Suppose a short run suggests that one action at each state is best. To test that policy, ask where a single change of action could help.

If the policy is wrong, its own discounted value must lie in some small box of possible values. At least one alternative action has a positive advantage at that value. These two facts give simple inequalities involving the next state and the reward. Each box and action therefore specifies a case to test.

For each case the learner keeps a running product of positive factors. In a case consistent with the real process, the next factor has expected value at most one, even given the past. The learner accepts its proposal only when **every** product is large. If the proposal is wrong, one of those products must then have grown unusually large. This controls false acceptance regardless of how many cases were tried.

## Where to sample

The pilot estimates how rapidly each product will grow at each state and action. A linear program chooses a sampling rule to improve the slowest growth. It must respect the flow of a single trajectory. One cannot indefinitely sample a state more often than one enters it.

The manuscript argues that with sufficiently small error probability $\delta$ the expected number of observations has leading coefficient $T^*(M)$ in front of $\log(1/\delta)$. This is the navigation lower bound of [Al Marjani, Garivier and Proutière](https://arxiv.org/pdf/2106.02847v1#page=4). It uses a different set of tests for the generative model of [Taupin, Jedra and Proutière](https://arxiv.org/pdf/2208.05633v1#page=3), with the full finite feature table given.

## The catch

Computational work per observation is polynomial. The first-order guarantee is for a fixed instance as $\delta$ tends to zero. Even the first split in every coordinate of the proposed grid can take an extremely small $\delta$. Section 11 gives a second test for that early regime. It checks the two possible signs of a prediction error at each state and action. A slower fallback covers inconclusive runs. The paper also gives an additive approximation to the tabular information rate with exponential dependence on the state count.

The [formal scope](review/scope.md) covers finite calculations. Human review and priority remain pending.
