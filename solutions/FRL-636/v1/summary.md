# Learning through changes without knowing their size

A policy can do worse today even if nothing in the environment changed. The episode might simply have started in a different state. In the problem posed by [Mao and colleagues](https://arxiv.org/pdf/2010.03161v1#page=4), every start can be different at no cost to the variation budget. How can the learner tell when an old policy has actually gone stale?

## Put both policies through the same stretch of episodes

The main learner continues to update on a random half of the episodes. Occasional fresh learners get their own random assignments over the same intervals. A test can end an epoch when a new policy pulls ahead, or stop running when it falls behind. The main learner ignores information obtained by the tests. This makes it possible to reason about what would have happened had a particular test never been activated.

A fresh learner needs time to learn. For shorter bursts the proof uses a second observation. Every update takes upper and lower estimates from the same observations. The sum of their squared differences, counting only positive widths on **chosen actions**, has a deterministic bound. It limits the total cost of short intervals, even when we identify them after the fact.

## What the bound says

Write $T$ for steps, $H$ for steps per episode, $S$ for states, $A$ for actions and $\Delta$ for total variation. With at least two states and actions, the proposed expected regret rate, up to logarithms and capped by $T$, is
$$
 H\sqrt{SAT}+(SA\Delta)^{1/3}H^{2/3}T^{2/3}.
$$
The first term is the cost of learning a fixed environment. The second becomes as large when $\Delta=H\sqrt{SA/T}$. Omitting the first term gives a false target at some budgets allowed by the question.

The lower bound holds at every sample size. The model-free upper bound matches it when the number of episodes is at least $HSA(H^{16}+H^{27}\Delta)$. This is a large sufficient threshold. The algorithm never uses $\Delta$. With one state, only reward learning remains and the drift term loses the $H^{2/3}$ factor.

The [paper](manuscript.md) gives the finite-sample bound and proof. The [formal scope](review/scope.md) describes which finite calculations are checked. The [source comparison](review/literature.md) credits the earlier lower exponent, value updates and replay methods. Human technical review and priority remain pending.
