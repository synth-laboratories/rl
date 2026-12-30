# FRL-642 · Can a grid hide the best action?

Imagine observing a noisy physical system once a second. You can adjust the control at each observation. At the end you learn how well the episode went. What would enable you to learn a good controller without estimating the physical laws?

The manuscript uses the **optimal advantage**. It measures how quickly you lose value by choosing the current action, assuming you can act optimally thereafter. With the reward convention it is always nonpositive and its maximum is zero. An episode's expected return equals its optimal start value plus the expected integral of this advantage.

That identity suggests a test. Pick a candidate with a high start value and repeatedly act to make its advantage zero. Compare the return it predicts with what you actually receive. A persistent shortfall lets you rule out candidates. The analysis allows the return and the features from the same episode to be correlated.

At horizon one, suppose the optimal advantage uses $d$ known features and belongs to a specified normalized class. With enough smoothness the proposed worst-case regret over $N$ episodes has order
$$
 d\sqrt N + N\Delta
$$
up to logarithms and a cap proportional to $N$. The first term pays for learning. The second pays for waiting until the next observation, $\Delta$ units of time away, to change the control.

**With less smoothness, another cost can appear.** At fixed weak order $k$ it is $\sqrt d\,N\Delta^k$ up to logarithms. In the key example, an unobserved change of clock alters the motion inside each interval. Until the learner tests a particular direction, it can see exactly the same grid states and final reward across many possible laws with high probability. The direction matters for which action is best. At first order this construction permits rapidly varying volatility and drift. With sampled rewards alone, a simpler example also keeps their time Lipschitz constants bounded.

Few unknown physical parameters by themselves give a much weaker promise. Even a one-dimensional state can conceal exponentially many action experiments.

The [formal scope](review/scope.md) distinguishes the finite arguments checked in Lean from the proposed results about diffusions. The method can require expensive optimization. Human review is pending and priority is unestablished.
