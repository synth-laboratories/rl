# FRL-619 · What a single trajectory reveals about optimal Q

Suppose a learner sees a stream of transitions and rewards, then discards each record. Can it estimate the value of every first action as accurately as the local variance predicts?

**For each fixed problem, the proposal gives a positive answer.** The method stores a constant number of real values per state-action pair and knows the sample budget $T$. It chooses a preliminary value table, spends most of its observations estimating one Bellman update there, then estimates much smaller changes on fresh blocks. At a unique optimum the leading expected error is bounded by a constant times
\[
\sqrt{\nu^*\log(2SA)/T}.
\]
Here $\nu^*$ is the largest marginal variance after propagating the noise through the optimal policy, with stationary visit frequencies included. The remainder decreases as $1/T$ up to logarithms. It is linear in mixing time divided by minimum stationary mass, and can grow when the best and second-best actions are close.

**Uniformly over small gaps, the answer is negative.** Even a learner that keeps every sample can face a factor of order $\sqrt S$ over that benchmark. In the example, rewards are deterministic and the chain forgets its initial pair after two steps. One of many actions gives a small advantage in each context. Taking the maximum adds all those advantages with the same sign. The observations can hide their common size even though every optimum is unique. A version of the estimator with a penalty pays at most a factor of order $\min\{1/(1-\gamma),\sqrt{S+1}\}$ in the leading term, with a logarithm specified in the [paper](manuscript.md).

Ordinary averaging has a separate problem. At a tie, identical optimal actions can receive different amounts of noise while the iterates approach equilibrium. In a chain with just two actions, changing the exploration probabilities at a single state can change the error rate. Section 7 gives a test for the stated learning rule.

The [earlier work](review/literature.md) includes single-path variance reduction, plug-in limits at ties and Gaussian approximations under regularity conditions. Lean covers a finite estimation lower bound and supporting results. See the [scope](review/scope.md) and [exercise](exercise.md). Human review and priority remain pending.
