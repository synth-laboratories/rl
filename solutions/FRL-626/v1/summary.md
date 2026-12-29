# FRL-626 · When a smaller step cannot save the game

A controller tries to lower the total cost. A disturbance tries to raise it. Both change their feedback gains by a gradient step of the same size. Is there a schedule that always keeps the system stable and converges to the saddle?

**No.** In the [proposed solution](manuscript.md), both players act on just one state. Start with a controller that keeps the worst-case cost finite, and a pair of gains that multiplies the state by $0.99$ per period. At that point every positive simultaneous step pushes the multiplier closer to $1$ or past it. A step that stays inside the stable region leaves the same obstruction in place. No adaptive sequence of shared steps reaches the equilibrium. Even the sum of all safe steps is bounded.

**The update order matters.** A schedule fixed before seeing the start fails under either alternating order too. But in the same scalar game a controller-first rule with exact knowledge of the game can choose its step after seeing the current pair. It succeeds from every feasible start. On the difficult starts, the sharp threshold for the fraction of the current margin one can insist on keeping at the first substep is one half. Recomputing the second gradient close to instability is what lets the disturbance reverse the drift.

**How close to instability?** A second example gives a quantitative warning. With two different disturbance penalties, if the initial margin is $x$, the best minimum margin a successful controller-first trajectory can maintain can be of order $x^9$. With more penalties, the exponent is $3^d$ for a polynomial approximation degree $d$. Switching orders can reduce that exponent to $3^{d-1}$.

The [formal scope](review/scope.md) distinguishes the checked scalar obstruction and spectral inequalities from the recovery constructions in prose. A general adaptive controller-first rule for all games is still an open issue. The [literature note](review/literature.md) credits previous examples of destabilization. Human review and priority assessment remain pending.
