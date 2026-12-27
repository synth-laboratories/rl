# FRL-737 · Which skills must a policy library store?

A fixed library can help in two ways. An agent can select one stored policy for the whole task. Or it can compare the actions suggested by exact continuation values from every stored policy at every state. The second procedure is generalized policy improvement (GPI).

**The largest saving.** In a one-decision problem, GPI evaluates all actions directly. One stored policy suffices even when selecting whole policies requires a large library. In fact the largest possible compression factor equals the largest whole-policy library requirement.

**The hardest environments.** Imagine the first decision commits the agent to a route whose payoff requires later choices to agree with the task. A good action may look bad because none of the stored continuations knows how to finish the route. In dimension \(d\ge2\), write \(R\) for the feature norm bound divided by \(1-\gamma\), and \(\varepsilon\) for the allowed error. Up to factors depending only on fixed \(d\), the worst required number of GPI policies is
\[
 \left(1+\min\{\sqrt{R/\varepsilon},\ \gamma R/\varepsilon\}\right)^{d-1}.
\]
A separate dimension-uniform estimate shows when the library size grows exponentially in \(d\). [Paper §§1–4](manuscript.md)

**Can we select the best library efficiently?** No, unless P equals NP. Even a budget of three policies rules out any polynomial multiplicative approximation factor on positive optimum values in general rational inputs. Checking a given library for zero loss is coNP-complete under lexicographic ties. The [paper](manuscript.md) also classifies deterministic one-policy selection and explains why a supremum or infimum need not be attained.

[Exact assumptions](review/scope.md) · [Earlier work](review/literature.md) · [Exercise](exercise.md)

Human technical review is pending. Priority is unestablished.
