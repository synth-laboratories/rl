# Can paid-feedback bandits learn logarithmically without a rare-context penalty?

**Yes.** Buying feedback only when some contexts look difficult creates a problem. One context might appear once in a million rounds. Waiting to observe it repeatedly can make a regret guarantee useless.

## How common observations can help

The mean loss of an arm is linear in the context. A label for that arm therefore carries information about other contexts. The learner corrects for which labels it bought using the covariance of its query choices.

After a short calibration phase in the stochastic setting, the rule tracks at most $dK(K-1)$ auxiliary comparisons for $d$ features and $K$ arms. These are calculations on the estimates. They require no data from invented contexts. Whenever two leading actions are close at a real context, some signed comparison also looks uncertain.

This lets the learner buy data often enough to handle adversarial losses, then reduce its spending when the observations support a stable choice. The rule never needs to know which regime it is in.

## What the rates include

The regret counts both mistakes and purchases. For a fixed positive price the proposed bounds are

| Regime | Expected regret |
|---|---|
| Fixed linear means with a minimum gap $\Delta>0$ | $O(\Delta^{-2}\log(2T))$ |
| Losses fixed in advance by an adversary | $O(T^{2/3})$ |

The hidden constants may depend on the number of arms, the dimension, the price and the maximum covariance leverage $B$. With those fixed, the constants are uniform over finite support sizes and minimum context probabilities. The learner uses the known context distribution. Its **computation** can still grow with the support size.

The first construction explains the geometric argument. Sections 7–10 give the stronger rule with polynomial dependence on dimension. Section 11 checks the horizon and gap exponents under paid feedback.

[Full argument](manuscript.md) · [What Lean checks](review/scope.md) · [Earlier work](review/literature.md) · [Exercise](exercise.md)
