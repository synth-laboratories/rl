# Inverse coverage in a two-feature comparison model

**The lower bound.** For ordinary comparison bits, `FrontierRL.LabelCoverage.inverse_coverage` covers a finite experiment with a rare informative comparison, two signs, and any randomized test on its records. For $\alpha\le\xi\le1/4$ and $n\alpha\ge36$ it gives a failure probability above $1/3$ for one sign at separation $t=\alpha/\xi$. The proof couples both signs to a null experiment with a common label law, counts the required edits and enforces the hard budget on overflow. The policy losses sum to $t$, so the lower threshold is $t/2$. This suffices for the inverse-coverage order in the question.

**The reduction.** The certificate checks the logistic identities and scalar inequalities. The paper constructs the feature basis, calculates its second moment and identifies the reduced informative-pair experiment with the observations in the contextual bandit. It explains the reduction from a learned stochastic policy to a sign decision and the interpretation of probability at a threshold.

**More precise results.** The formal file includes bounds on the projected signal, convexity of the product of the signal and its argument, and `decision_probability` under explicit mean, variance and shift hypotheses. The finite-design argument establishing those hypotheses, the sharp limiting minimax constant, the higher-dimensional embedding, postprocessing of channels and the privacy-order extension rely on the written proof. The certificate does not claim a formal derivation of those full statistical experiments.

[Lean source](../lean/Solution.lean) · [Verification record](verification.json) · [Proof](../manuscript.md)
