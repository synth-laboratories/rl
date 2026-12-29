# Formal scope

## Which comparison is checked?

The named statement is `HiddenProgress.convex_query`. It concerns the deterministic comparison inside Lemma 3. Each state has an action vector at the center, a direction for each possible preferred action, and a list of allowed scales. A unit displacement gives a short row. A hidden table chooses one of the directions and a scale at least one at each state. The objective adds a separate convex loss for each action vector.

The finite argument compares the loss on a long displacement with the losses at the center and at the short displacement in the same direction. It uses the nonpositive mean of the short gains. At a state where the hidden letter has the smallest short gain, changing to a letter of largest short gain saves at least the range. At other states chosen for replacement, copying the actual row suffices.

A public word specifies a unit-scale row at each state. The comparison allows changes on a bounded set of states. It takes a bound on the hidden score on the remaining states and a lower bound on the score of a public word there, with any deficit covered by the available replacements. The conclusion is the existence of a permitted table with loss at most that of the hidden table. This comparison permits equal loss. In the experiment the public alternative wins a tie.

## Connecting the comparison to the decision process

The formalization also checks parts of Lemma 2. Under specified moment and factorization identities, a nonnegative quadratic change of weights has total mass one and selects a public word with a large score. The derivation of those identities from limited independence is in the manuscript. The finite probability bound `HiddenProgress.query_probability` charges a strict win to a large tail score or too few costly letters. The two numerical tail estimates require additional arguments.

The layer calculations use a clock indexed by the number of elapsed transitions. Lean checks preservation of the best value, the strict reset probabilities, interpolation of the other action values and the fixed average over actions. In `HiddenProgress.layer_comparison` the menu uses the ordinary action vectors from §4 at all levels up to the layer limit. Lean checks that these vectors lie in the unit cube, have the required common center across possible preferred letters and give the planted table by scaling. The score and replacement hypotheses are still required. A separate two-state example checks a comparison for which the listed word needs a replacement.

## Limits of the check

The manuscript explains how frequently these deterministic conditions hold. The construction of the small list of words, the probability estimates and the full adaptive coupling remain manuscript arguments. The formal comparison does not by itself prove a query lower bound. It does not certify a full reinforcement learning algorithm, either of the two coverage families, the positive procedure with state-value regression or the value estimation lower bound.

The public claim is restricted to the stated black-box model. No lower bound for a solver given a full representation of the candidate functions follows. Human review and priority are pending.
