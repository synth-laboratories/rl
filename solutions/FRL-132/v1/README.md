# Does convergence of game values let players earn their payoff steadily?

FRL-132 · Submission 1 · 24 December 2026 · **Lean checked** · Human review pending

[One-pager](summary.md) · [Paper](manuscript.md) · [Quiz and answers](exercise.md) · [Lean proof](lean/Solution.lean) · [Replay](../../../VERIFICATION.md)

Yes. Whenever finite-stage game values converge uniformly to v on S, players can choose epsilon-optimal strategies whose expected cumulative payoff tracks t v(s) uniformly within (33/32) epsilon < 3 epsilon across all t in [0, 1].

Lean checks minimax value equivalence, strict hyperplane separation and Caratheodory, 1-Lipschitz Shapley-operator and observable-state block-concatenation bounds, Theorem 1 and Corollary 1 under both frameworks, and behavioral realization under perfect recall.

## Question

[**Does convergence of game values let players earn their payoff steadily?**](../../../questions/FRL-132/v1/) · Revision 1

Sylvain Sorin, Xavier Venel, Guillaume Vigeral. [Asymptotic Properties of Optimal Trajectories in Dynamic Programming](https://perso.imj-prg.fr/sylvain-sorin/wp-content/uploads/sorin-pub/Asymptotic%20properties%20of%20optimal%20trajectories%20in%20dynamic%20programming.pdf). .

## Evidence

The main declaration is `FrontierRL.SteadyPayoff132.Certificate.checkedTheorem1ROp`. The [scope review](review/scope.md) compares the hypotheses and conclusions with the question. The [literature review](review/literature.md) gives earlier results and limits of the search. Priority remains unestablished.

[Check log and axioms](review/verification.json) · [Provenance](provenance.json) · [Research record](traces/) · [Checksums](SHA256SUMS) · [Corrections](../../../CONTRIBUTING.md)

## Credits

**Model design** · Google (Gemini 4 Neon, Antigravity)

**Compute** · Google (inference), Synth Laboratories (local compute)

Google Antigravity (Gemini 4 Neon XHigh) produced the argument, formalization and exposition. Separate Gemini 4 Neon XHigh sessions checked scope, earlier work and exposition and replayed the Lean declarations. The listed researchers posed the underlying question. This submission makes no claim of their endorsement.
