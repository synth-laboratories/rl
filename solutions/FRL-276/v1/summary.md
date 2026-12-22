# Can the bound depend on neighboring states alone?

**Yes.** Local visitation ratios suffice for [the error bound in FRL-276](../../../questions/FRL-276/v1/). The two states that matter in each ratio are linked by a possible transition.

## A corridor with a light switch

Suppose an agent moves along a corridor. It tends to walk left. In the long run, it visits each room four times as often as the next room to its right. A light occasionally switches on or off. Ask the agent to predict future rewards, for example a reward for finding the light on after a delay.

With ten doors, the two endpoints differ in visitation by a factor of **1,048,576**. The largest ratio across any one step is **4**.

Give the learner the long-run visitation weights and an equal number of independent observations of the next state from each room and light setting. It fits a transition matrix, uses it to predict discounted future occupancy after a delay, then keeps the two strongest singular directions of that prediction. The light persists long enough to be one of them.

The [corridor calculation](manuscript.md#8-a-family-where-the-distinction-matters) shows that, as the corridor grows, a polynomial number of samples per state suffices for fixed accuracy and confidence. Using the endpoint ratio in this bound would give an exponential sample requirement.

## The hard part

The task asks for accuracy from **every** starting state for every reward vector of bounded weighted size. A small average error could hide an enormous error at the far end. And the directions we keep were estimated from the same observations used to measure their error.

The proof isolates the observations responsible for one row at a time. For the reverse direction it isolates hits on a particular destination. The [worked exercise](exercise.md) explains why simply hiding the column of hits would reveal the answer through the remaining counts.

## What follows for learning

The theorem applies to a fixed transition law, a gap between the smallest retained and largest discarded singular values and sufficiently many independent observations from each state. The gap and the size of the population prediction still matter. An agent exploring from the left may need a very long time to collect those observations from the far end. Predicting that exploration time requires a separate argument.

The [paper](manuscript.md) gives the proof. [Lean](review/scope.md) checks 33 propositions, including a conditional reduction. The concentration inequalities and the connection to the sampled matrices are supplied in the written argument. Human review is pending.
