# FRL-776 · The cost of knowing when to ask a mentor

For bounded Euclidean diameter and known smoothness reference law, the manuscript gives matching regret bounds at each query budget bounded away from full querying. At fixed positive parameters the balanced regret and query cost scale as $T^{2n/(2n+1)}$ in dimension $n$. The source reductions already give that balanced upper exponent by retuning. The manuscript adds matching lower bounds, budget and smoothness dependence, and a variational characterization valid through the full-query boundary. With unbounded diameter and positive transition sensitivity the uniform balanced loss can be linear. [Manuscript](manuscript.md)

Persistent errors in hidden distances add a resolution floor. Independent offline samples from the reference law, labeled by the actual mentor, give a stronger upper bound. A constant transition sensitivity of zero still requires an actual mentor-action witness, because an action outside the mentor's image can have arbitrary transition behavior. Rewards are used for scoring and are concealed during play. [Manuscript](manuscript.md)

The [formal scope](review/scope.md), [exercise](exercise.md) and [literature review](review/literature.md) describe the evidence. Human technical review is pending. Priority remains unestablished.
