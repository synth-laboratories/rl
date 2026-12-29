# FRL-621 · When should a learner replace an old estimate?

An agent sees a state, chooses an action and learns from a reward and the next state. The trouble begins when it uses the same experience to decide how good that next state was. A confidence bound for a fixed target may no longer apply if the target was learned from those observations.

The [proposed solution](manuscript.md) keeps two estimates of future value, one high and one low. When a local regression begins, it **freezes both estimates**. The regression uses only experiences collected afterward.

The learner can tell when the old estimates have become costly. At every state it reaches, it compares the gap between the frozen estimates with the gap between today's estimates. It starts a fresh regression only when the accumulated difference is large enough. The key proof counts how often this can happen, even if each replacement is triggered at a different input. The [exercise](exercise.md) works through a small example.

For a Matérn kernel of **any positive smoothness** $\nu$, Theorem 1 proposes regret of order
$$
 \sqrt{T\gamma_T}\quad\text{up to logarithms and a polynomial in the horizon}
$$
over $T$ episodes. Here $\gamma_T$ measures how much information can be obtained from $T$ kernel evaluations with fixed noise. The ambient exponent is $(\nu+d)/(2\nu+d)$ in dimension $d$. The lower example allows the action alone to vary in $d$ dimensions. On some product domains the transition-density model of [Hu and Simchi-Levi](https://arxiv.org/pdf/2610.34045v2#page=7) gives a faster rate. The proposed result here allows atoms in the transition law.

**How much does smoothness matter?** One extension requires smoothness only of the optimal action values, at greater cost in the horizon. Another compares two continuous kernels on the same action circle. They have identical eigenvalues under uniform sampling and the same leading information gain. With eigenvalues decaying as $n^{-3}$, their proposed minimax regret rates are $T^{2/3}$ up to logs and $T^{3/4}$. The second kernel puts large weights on very high frequencies. A single action can encode many independent choices.

The [formal scope](review/scope.md) and [literature comparison](review/literature.md) separate what is checked from the proposed statistical results and the earlier claims. The wider question for arbitrary kernels and the best horizon dependence remain open. Human review and priority are pending.
