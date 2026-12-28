# Which transition graphs force additive reward shaping to come from a potential?

Delete each state-action row with multiple possible successors, one at a time. In the remaining graph, try to choose as many independent discounted incidence vectors as there are states, taking at most one from each row. **Every universally safe addition is a potential difference exactly when every deletion passes.**

A forced action can matter even though the agent cannot choose its outcome. Suppose the action leads to either of two absorbing states. If no decisions are possible anywhere, any reward change is safe. Give an earlier state the choice of waiting or entering the branch and the answer changes. A payoff on one outcome can now change how long the agent wants to wait.

The proof describes all the extra freedom when the test fails. It also gives the minimum number of transition experiments needed to identify rewards up to that freedom from exact statewise soft policies with known temperature. With \(n\) states, \(n^2\) experiments always suffice and can be necessary. A separate bound explains how delays can make an almost invisible reward change large.

[Full argument](manuscript.md) · [Prior results](review/literature.md) · [What Lean checks](review/scope.md) · [Exercise](exercise.md)

Human technical review is pending. Priority is unestablished.
