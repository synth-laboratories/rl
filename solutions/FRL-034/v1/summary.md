# What passive prediction has to remember

Suppose an agent learns from a stream of states without seeing which actions produced them. It maps each state to a code and tries to maximize the information the current code gives about the code several steps later. When does that keep every distinction the agent might need for control?

The answer depends on two kinds of predictions. For each state, list the distribution of the state a fixed number of steps ahead. Then list the distribution the same number of steps back. Both lists come from the policy that generated the observations.

**Group states only when both lists match.** Within each group, compare the distribution of the very next state under each action separately. Every maximizing encoder merges only states with identical optimal values for each action and every state reward exactly when these comparisons all match.

Why check the past? The same encoder is used on both sides of the prediction. A state that sometimes appears as the starting point also appears as a destination. For the code to preserve all the information, it must work in both roles.

## A coin can hide the effect of an action

Consider two states and two equally likely actions. In one environment both actions choose a fresh state by a fair coin. In another the first action stays put and the second flips the state. The entire sequence of observed states looks the same in the two environments. It is a sequence of independent fair draws.

A constant code predicts as well as anything else in both cases. But if arriving in the second state pays a reward, knowing what “stay” will do matters in the second environment. Matching passive predictions cannot resolve that difference.

The theorem assumes finite states and actions, positive stationary probability for each state, a discount strictly between zero and one, a code alphabet large enough to name every state, and independent draws from the encoder. The first reward arrives after the chosen action. The test needs knowledge of how actions change the world. It does not extract those effects from passive data alone.

[Full argument](manuscript.md) · [Lean proof](lean/Solution.lean) · [Scope review](review/scope.md)
