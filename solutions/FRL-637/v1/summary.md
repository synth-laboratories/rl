# FRL-637 · When changing menus hide changing rewards

Suppose a recommender sees a new list of choices each round. Preferences can change too, but by a total amount at most $P$. The question asks how much reward is lost relative to the best choice at each time, and whether the recommender needs to know $P$.

**With a known budget**, the [proposed solution](manuscript.md) gives the minimax rate, up to logarithms,
$$
 \min\{T,\ d\sqrt T+d^{2/3}P^{1/3}T^{2/3}\}.
$$
Here $T$ is the number of rounds and $d$ is the number of features. The proof builds on [linear expert advice with changing menus](https://proceedings.mlr.press/v23/bubeck12a/bubeck12a.pdf#page=7). The procedure tracks a finely spaced list of possible preference vectors. A fixed vector can recommend different actions when the menu changes. The analysis pays for how often the vector needs to change, even though its recommendation might change every round. This is an existence result with exponential running time.

**With an unknown budget**, the order in which the environment supplies the menus matters.

* When all menus are fixed before play, a single policy attains this rate up to logs. It runs occasional shorter tests and compares them with a main learner on separate randomly assigned rounds. It needs to see only the current menu.
* When menus can react to past actions and rewards, such adaptation is impossible in general. Take three features and a total variation budget of one. Matching the stationary rate forces regret of at least order $T^{3/4}$ up to logs, compared with $T^{2/3}$ for a known budget. The manuscript gives matching tradeoffs in higher dimensions and a separate one for a bound on the number of changes.

The lower bound uses two experiments. In the first, preferences are fixed. In the second, a hidden part of the preference vector is redrawn at predetermined times. Each menu is chosen so the next observed reward has the same law under either experiment, whatever action the learner chooses. Yet someone who knew the hidden preference could often pick a better option. The parameter path itself never reacts to the learner.

The [scope note](review/scope.md) identifies which arguments are formalized. The [literature review](review/literature.md) explains the relation to earlier adaptive switching bounds and replay methods. Human review and priority assessment are pending.
