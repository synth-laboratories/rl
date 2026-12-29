# FRL-625 · The price of a large control input

A controller has to learn how an unknown linear system responds to its inputs. Each observation contains a bounded disturbance chosen before the experiment. Could the controller send a pulse so large that it can see the response through the disturbance?

**Yes, if large inputs are cheap enough.** With one Lipschitz constant for all outputs and inputs, a pulse of size $\sqrt T$ costs order $\sqrt T$. It can reveal each of a fixed number of response coefficients to accuracy of order $1/\sqrt T$. The [proposed algorithm](manuscript.md) uses one pulse per input direction. A recurrence extends these estimates to the rest of the response without accumulating a fresh error at every lag. The resulting worst-case regret has order $\sqrt T$. This is a deterministic guarantee with no input limit.

[Assumption 3 in the source paper](https://arxiv.org/pdf/2001.09254v1#page=6) allows the Lipschitz constant on a ball of radius $R$ to grow proportionally to $R$. With this interpretation **the exponent is two thirds**. The proposed lower bound is $cT^{2/3}/\log(2T)-1$ even for a fixed public cost and just two plant states. The gap of a logarithm to the upper bound remains open.

A constant limit on input size also gives exponent two thirds for globally Lipschitz costs. Allowing the limit to grow like $T^{1/4}$ gives the intermediate rate $T^{7/12}$. The [exercise](exercise.md) explains this example. In the hard family the hidden quantity is the sign of a small response. Switching between ordinary actions and making a large excursion both reveal information, at different prices.

These bounds use the full cost function after each decision, known quantitative stability bounds and a common bound on the comparison controllers. The learner may use a known stabilizing controller if needed. A finite actuator limit must be large enough for the working class. Allowing every stable controller with unrestricted order and gain can make even the known-system problem have linear regret.

See the [formal scope](review/scope.md) for the finite statements and the [literature comparison](review/literature.md) for previous work on identification and switching. Human review and priority remain pending.
