# Can one fixed-budget learner attain the best error exponent on every thresholding instance?

FRL-348 · Revision 1 · Open question · Posed 16 Mar 2023 · [FrontierRL](https://frontierrltheory.com/questions/frl-348.html)

Exploration › Fixed-budget pure exploration · Gaussian thresholding bandits · Exact error exponent

A learner allocates observations to classify the sign of every arm’s mean relative to a known threshold. Can one strategy attain the strongest possible asymptotic error exponent on every Gaussian instance?

## Formulation

Fix K≥2 and K independent Gaussian reward streams of unit variance and unknown means µ∈(ℝ∖{0})ᴷ. The known threshold is zero. For every integer budget T≥K, a policy A_T adaptively takes exactly T observations and returns the K signs. Let p_{A,T}(µ) be the probability of at least one wrong sign, including learner randomness. A family A=(A_T) is consistent if this probability tends to zero at every admissible µ. Its rules cannot use µ. Write Γ_A(µ)=liminf as T→∞ of log(1/p_{A,T}(µ))/T, with zero error corresponding to an infinite exponent. The static oracle chooses its fixed sampling proportions using µ but recommends the empirical signs. Its exponent is Γ_sp(µ)=1/(2Σᵢµᵢ⁻²).

$$
\exists A^\star\text{ consistent}\ \forall\mu:\quad\Gamma_{A^\star}(\mu)=\sup_{A\text{ consistent}}\Gamma_A(\mu)
$$

For each fixed K≥2, is there one consistent family that attains the pointwise supremum over all consistent families at every instance? The question specializes Degenne’s open thresholding problem to Gaussian rewards. It uses exponents in place of reciprocal complexities, translates the threshold to zero and fixes variance to one.

## What the evidence establishes

- **Degenne · 12 Jul 2023** · [Theorem 7 and discussion following it; Theorem 1 on p. 6, p. 11](<https://proceedings.mlr.press/v195/degenne23a/degenne23a.pdf#page=11>) — For static sampling followed by empirical sign decisions, the oracle exponent is the rate stated in the setup. If a class containing static allocations admits one optimum everywhere, Theorem 7 implies its rate must equal that oracle’s rate.
- **Ouhamma et al. · 18 Oct 2021** · [Theorem 1; Theorem 2 and Corollary 1, p. 7, p. 4](<https://arxiv.org/pdf/2110.09133v1#page=4>) — This analysis improves the constant in the exponent of the APT-type thresholding guarantee and treats aggregate sign errors. At fixed K the aggregate and all-sign error have the same exponent. The exact exponent remains outside these guarantees.
- **Qin & You · 27 May 2025** · [Section 3.6.2, Theorem 6; Section 2.5.2, p. 11; Remark 4, p. 17, p. 23](<https://arxiv.org/pdf/2310.19319v3#page=23>) — A thresholding allocation rule converges strongly to the optimal static sampling proportions and supports fixed-confidence efficiency. That convergence does not identify the exponential decay rate of its unconditional fixed-budget error.
- **Goldberger · 13 Jul 2026** · [Conclusion, p. 12](<https://arxiv.org/pdf/2607.11635v1#page=12>) — For the different task of selecting one best arm with K≥3, the 2026 preprint reports nonexistence of a consistent family whose exponent matches the static oracle everywhere in one-parameter natural exponential families.

Selecting only the best arm, deciding whether any arm exceeds the threshold, or permitting an approximation interval around the threshold changes the decision problem.

## Source

Rémy Degenne · [On the Existence of a Complexity in Fixed Budget Bandit Identification](<https://proceedings.mlr.press/v195/degenne23a/degenne23a.pdf#page=13>) · COLT 2023, PMLR 195 · Section 6 Conclusion, p. 13.

[Original preprint, conclusion, p. 12](<https://arxiv.org/pdf/2303.09468v1#page=12>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-348) · [All questions](../../../README.md)
