# Can one expert action per visit suffice for agnostic online imitation?

**Yes.** A learner can return one of its candidate policies, even if the expert is stochastic and falls outside the class. One fresh expert action at each visited history is enough. Neither the transition probabilities nor the expert’s action probabilities are needed.

Suppose the best of \(M\) candidates has error \(e_*\). Here error means squared Hellinger distance between the laws of **whole trajectories**, with the convention \(1-\sum\sqrt{pq}\). After \(n\) episodes the selected policy has error at most
\[
 C\left(e_*+\frac{\log(M/\delta)}{n}\right)
\]
with probability at least \(1-\delta\), for a universal constant \(C\). The bound holds simultaneously over training. Episode length is absent from the episode count. Each episode still uses one expert label per decision.

## Why a comparison is possible

Two candidate policies may visit completely different states after their first disagreement. The learner can nevertheless sample the **same distribution of shared prefixes** from a rollout of either policy. Along that prefix, it compares the observed expert labels to a simulated tuple of labels. A symmetric comparison lets a single rollout inform every candidate. A final selection step chooses one policy for deployment.

## How label noise changes the answer

A known replacement mechanism can make constant-factor approximation much more expensive. In the worst case over episode lengths, keeping the factor fixed can require an exponential increase in sample size relative to the usual noise-dependent rate. The manuscript gives matching bounds in order, along with a separate analysis when episode length is fixed.

[Clean result and extensions](manuscript.md) · [Prior results](review/literature.md) · [Formal scope](review/scope.md) · [Worked exercise](exercise.md)

Human technical review is pending. No priority claim is made.
