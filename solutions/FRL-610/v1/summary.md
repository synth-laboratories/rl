# FRL-610 · Which observations identify a good decision?

Suppose you know how hard it is to predict the data and how much a wrong decision could cost at every level of statistical uncertainty. Can you infer the cost of learning to act?

**The proposed answer is negative for these two global curves.** Consider two games with the same observations and the same list of possible reward vectors. In one game the best action is determined by an easy feature of the hidden model. In the other it depends on a feature that takes much longer to identify. The reward is visible in both. Even the entire constrained Decision-Estimation Coefficient (DEC) and the costs of online estimation can coincide.

For example, let $\log(1+T)\le d\le T$. A pair of finite games with $\log|\mathcal M|$ of order $d$ can have expected minimax regrets of orders
$$
 \sqrt T \qquad\text{and}\qquad \sqrt{Td}.
$$
One-step likelihood ratios stay bounded. Taking $d$ of order $\log T$ gives polynomially many models. These are families of examples indexed by the design horizon $T$. Section 5 of the [paper](manuscript.md) bounds the largest possible ratio for a fixed one-step regret and a bound on likelihood ratios. A separate example needs just two actions, allows zero probabilities and gives a ratio of order $T$.

**A more informative calculation keeps each cost beside its observation law.** [Peng](https://hexagonmath.org/pdf/2612.02871v1#page=3) already gives a sharp constant-factor comparison using one-step experiments and a terminal decision. Sections 6–8 approach the value from below. Replace the fixed horizon by the time to collect $k$ successes, each round succeeding independently with probability $k/T$. Among homogeneous absorption clocks with at most $k$ transient states and mean $T$, this gives the best worst-case fraction of the fixed-horizon value. With finite model and action sets, the calculation uses one collection of inequalities per phase. The number of rows in a collection can be enormous.

Lean checks the two-action construction for decision rules on observation prefixes. See the [scope](review/scope.md), [prior work](review/literature.md) and [exercise](exercise.md). Human review and priority remain pending.
