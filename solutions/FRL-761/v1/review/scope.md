# Scope of the reward-dimension result

The input consists of a finite discounted controlled Markov process and an explicit list of rational stationary policies. The number of states is part of the input. The fixed budget counts reward coordinates. Pareto dominance is evaluated among listed policies and the order result uses common linear scores in the given occupancies. The decision problem has a polynomial-time algorithm at dimension one and is NP-complete at every fixed higher budget. The paper separately treats a finite set required to be exactly the winners over the entire randomized stationary class.

The loss criterion in the [question](../../../../questions/FRL-761/v1/question.json) optimizes a scalar reward for one given environment and then takes the worst of its maximizers. The exact vertex formula allows any bounded policy utility. Replacing vertex floors by deterministic values needs utility constant on each occupancy fiber. The multiobjective comparison assumes utility is bounded on each finite hull. The normalized max-min bound is sharp even over unrestricted stationary policies. For risk measures the sharp bounded-return constants are over finite menus as suprema. Over all stationary policies the paper gives the exact instance formula and matching orders in return scale for fixed nontrivial risk parameters. Those examples leave the sharp uniform normalized constants in that narrower class undecided.

## What Lean checks

The [Lean file](../lean/Solution.lean) and [compiler record](verification.json) give 27 checked statements.

* The threshold, Pareto and within-level comparison tests are each equivalent to proper hypergraph coloring under the stated conditions. The Pareto direction handles tied maximizers and translates of bad points. The order argument covers the variant demanding strict tradeoffs and checks the tag spacing inequality.
* Given the two exposed-face facts and utility floors, the vertex guarantee is least among attainable worst-loss bounds. The coordinate-sum argument and the matching family of mixtures check the max-min result.
* The risk calculations check inequalities for the upper bounds, the variance branch, the two-attempt identity and a strict gain with explicit parameters.

The [paper](../manuscript.md) supplies the Boolean embedding, complexity classification, cross-level construction, polytope and cone arguments, probabilistic interpretations, limiting distributions, and the modal comparison. The certificate covers mathematical components of these arguments. It does not formalize the entire MDP reduction, complexity classes or stochastic process.

Human technical review is pending.
