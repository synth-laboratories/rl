# Scope of the two results

**No.** The prior-independent information-ratio question in [FRL-772](../../../../questions/FRL-772/v1/question.json) fails over all rate-optimal reconstructions, at fixed dimensions even for exact optimal tables. At a fixed positive distortion **every** optimizer fails on the four-action family of §3a. At exact precision the choice can matter. At zero distortion posterior resampling conditional on the exact table gives a polynomial bound. A different example forces linear action dependence for every exact optimizer. The regret comparison and information-budget objections have explicit, distinct hypotheses in §§2–4 of the [manuscript](../manuscript.md). Only the two-episode implication for Theorem 2 uses the zero-over-zero convention.

Restricting outputs to the prior support and giving the prior full topological support are separate robustness tests in §3b. The continuous-prior argument uses a dual slack estimate and conditional data processing. These implications are proved in prose.

The positive bound controls regret in the real environment. The reference channel in the proof remains fixed while the learner may change compression after every episode. The finite-span extension assumes measurable factors and conditional laws. No claim of a sharp horizon exponent is made.

For stationary discounted policies, values at every state and worst-case surrogate tie breaking, the model-informed worst-case minimum is one stochastic profile per action at exact precision and in the stated error window. Tests fixed before seeing the model have different quantifiers. The manuscript gives a sharp universal deterministic result, a finite-precision obstruction for arbitrary preselected profiles, an exact generic menu, an adaptive discovery procedure and an instance-specific decision criterion. It does not identify the best query complexity at every noise level or the minimum in every other access protocol.

## Formal coverage

The [Lean file](../lean/Solution.lean) has [118 checked declarations](verification.json).

* Binary entropy as a function of variance, the finite mean-square rate inequality and attainment identities.
* The four-action construction’s parameter range, scaling, Gaussian likelihood bound, unique contact point, discrete divergence rigidity, posterior balance, signal and arbitrarily large positive-denominator ratios.
* Two-state rewards, optimal tables, loss and information arithmetic, unbounded ratios, the strict positive-budget comparison and the conditional feasibility obstruction.
* Projected trace and rank inequalities, a finite divergence bound via square roots, weighted information and regret accounting.
* Existence of the capped value construction, policy mixing, stability and control inequalities, a kernel direction for every short menu, the word counting bound, deviation inequalities and the sharp universal tolerance threshold.

The written argument supplies the reduction to these statements, the six-point reduction and classification of minimizing laws, joint distributions and conditional independence, the sharper constant from Pinsker, the general-label argument, dynamic-programming interpretations, discovery iteration, genericity and decidability. Human technical review is pending.
