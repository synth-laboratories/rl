# When going greedy makes a good switch go bad

Imagine a controller that normally follows a safe route. Sometimes it hands control to a second policy. Which policy it used last affects the probability of handing over control again. If the second policy improves on the baseline one step at a time, the switching controller has a useful guarantee. Its expected discounted reward is at least the baseline’s from every state.

Suppose we know that value exactly. Can we discard the switching rule and simply take the action with the highest immediate reward plus discounted predicted value? He and coauthors proved an improvement guarantee for a single excursion. They asked how far it extends to repeated excursions.

**The guarantee fails even with four states and two actions.** The second policy can itself be the unique greedy improvement of the baseline. No estimation error, arbitrary tie or rare transition is needed. All the transitions in the example are deterministic.

## Two prices for a continuation

The switching controller carries a bit of memory. At a junction it can go on to a valuable opportunity. After a baseline action, its chance of staying long enough to collect the reward differs from the chance after a target action. Ordinary greedy selection uses the same continuation value for both.

In the example, access to the junction costs 159 and the discount is one half. The switching controller values the junction at 324. Paying to enter therefore looks profitable.

$$
-159+324/2=3.
$$

Once there, the greedy controller takes an immediate 312 and returns to the entrance. That makes a round trip lose three. It repeats the loss every two steps. Its value at the entrance is minus four. Staying put would have earned zero.

The proof checks the two possible memory states separately and then evaluates the policy actually deployed. For **every** strictly interior choice of discount and switching parameters there are rewards producing this reversal. This is a one-update result. It neither rules out other improvement rules that preserve the memory bit nor determines the behavior of every later iterate.

[Full argument](manuscript.md) · [Lean proof](lean/Solution.lean) · [Scope review](review/scope.md)
