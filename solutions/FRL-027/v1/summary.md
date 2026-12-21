# A forecast can run past the end of an episode

An agent knows several policies. For each one it can forecast the features it will collect over the next three steps. The reward is a fixed, initially unknown weight times the observed feature. To choose a policy, the agent combines each forecast with the most favorable weight still consistent with its data. It repeats this choice after every step.

Rupf and coauthors give a regret guarantee when the agent commits to a policy at the start of each episode. Does that guarantee survive if the agent keeps reconsidering? For the rule that always looks three steps ahead, **the agent can lose the same amount every episode, forever**.

## Two decisions

The example has no observation noise and only one reward feature. The agent starts by collecting one unit. It can turn left and collect a small immediate bonus, or turn right. Turning right appears better under a policy that would collect a larger bonus on the last step. So the agent turns right.

With two steps left, it reconsiders. A fresh three-step forecast now includes a large payoff just beyond the end of the episode. The agent switches policies and goes for that payoff. The environment resets before it arrives. The agent misses both bonuses.

The reference policy turns left. With discount one half its return is $33/32$. The learner gets exactly one. The cumulative difference after $n$ episodes is therefore

$$
R_n=n/32.
$$

There is no statistical tie at either important choice. The same positive optimistic weight multiplies both candidate forecasts, so learning the weight more accurately cannot reverse the rankings. Even the true weight would give the same two decisions.

The example concerns a rolling prediction window and a fixed episode clock. It leaves open the performance of a rule that shortens the prediction window as the deadline approaches. It also leaves the original episode-start guarantee intact. The distinction matters whenever a controller will be judged at a particular deadline but can repeatedly plan past it.

[Full argument](manuscript.md) · [Lean proof](lean/Solution.lean) · [Scope review](review/scope.md)
