# FRL-612 · When the reward depends on the action

Imagine replacing one person's data and watching everyone's recommendations except that person's. What exactly do we replace? One privacy experiment supplies a single fixed number for the reward, whichever action the person takes. Another supplies a row with one potential reward for each action. The learner still sees only one reward.

**These experiments give different answers.** Even with a single feature dimension and two choices, the difference at zero privacy parameters can be between order $\sqrt T$ regret and order $T$ regret. Here the rewards are bounded by one in absolute value.

The key calculation is short. Choose between two suggestions using a fair sign. Multiply that sign by a randomized sign whose mean is the observed reward. With a single fixed input reward their product is fair. In actual bandit play its mean is half the difference between the suggestions' mean rewards. The [paper](manuscript.md) uses those products to learn which suggestion to follow. The guarantee on fixed numbers is insufficient if the application requires protection of potential responses.

**Several dimensions.** For menus fixed before training, take $q=\min(K,d)$ and $b=\min(d,\log(2K))$. Under the scalar convention we propose the rate
$$
 \sqrt{dTb}+d^{1/4}\sqrt{qT}
$$
up to logarithmic factors in dimension, horizon and inverse privacy slack. The upper bound uses $\varepsilon=0$ and any $0<\delta<1/2$. The lower bound matches up to those factors when $T\ge C d^3$, $\varepsilon\le1/T$ and $\delta\le1/T^2$. To see the second term, imagine that only one option in each menu can give information. The learner has to detect an effect before it can safely change how it plays.

**Protection of reward tables.** A separate method gives an upper bound of order $\sqrt{dTb}+d^{3/2}/\varepsilon$ up to logarithms. It uses several independently perturbed copies of a regression calculation. Earlier work already gives additive privacy costs. The [literature comparison](review/literature.md) explains the differences in assumptions.

The complete minimax curve remains open. The [formal checks](review/scope.md) cover the two-suggestion comparison and parts of the higher-dimensional analysis. Human review and priority are pending.
