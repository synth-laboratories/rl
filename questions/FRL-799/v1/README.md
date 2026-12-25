# What is the exact query complexity and structural capacity dimension of Test-Time Training for approximate sampling from tilted sequence distributions?

FRL-799 · Revision 1 · Open question · Adapted from the formulation of 9 Jun 2026 · [FrontierRL](https://frontierrltheory.com/questions/frl-799.html)

Learning theory › Query complexity and capacity of Test-Time Training for sampling · Approximate prefix-marginal sampling over structured target classes F ⊂ Δ(Σ^n) · Minimax oracle query complexity f(n, |F|), infinite-class dimension and oracle efficiency

Without Test-Time Training, approximate counting-to-sampling requires Ω̃(n^2) prefix oracle queries, whereas knowing that the target lies in a structured class F allows TTT to break the n^2 barrier with Õ(n log |F|) queries. Yet a massive gap remains against the Ω̃(√(log |F|)) lower bound, alongside characterizing infinite classes, average-case oracle errors, and oracle-efficient algorithms.

## Formulation

Let Σ be a finite alphabet, n the sequence length, and F ⊂ Δ(Σ^n) a known hypothesis class of target distributions (such as tilted laws μ_V ∝ π_ref e^V for V in V). An unknown target μ* in F is accessed via a multiplicative R-approximate prefix marginal oracle μ̂ satisfying 1/R ≤ μ*(x_{1:i}) / μ̂(x_{1:i}) ≤ R for all prefixes and μ̂(x) = μ*(x) on Σ^n. Let f(n, |F|) be the minimax query complexity to μ̂ for outputting a sample within total variation distance δ of μ* when R, |Σ|, and δ are constants.

$$
\widetilde{\Omega}\Bigl(\min\Bigl\{\sqrt{\log|\mathcal{F}|},\frac{n^2}{\log^2 n}\Bigr\}\Bigr)\le f(n,|\mathcal{F}|)\le\widetilde{O}\bigl(\min\{n\log|\mathcal{F}|,n^2\}\bigr).
$$

Close the polynomial-to-exponential gap in f(n, |F|) between Ω̃(√(log |F|)) and Õ(n log |F|) (determining where the crossover to Θ(n^2) occurs), find the tight structural complexity functional C(F, n) governing infinite parametric TTT classes, relax L_∞ prefix approximation to average-case error, and determine whether computationally oracle-efficient TTT sampling algorithms match f(n, |F|) without enumerating F.

## What the evidence establishes

- **Rohatgi et al. · 3 Oct 2025** · [Theorem 4.1, p. 8, p. 8](<https://arxiv.org/pdf/2510.03149v1#page=8>) — Analyzes backtracking Markov-chain sampling with imperfect process verifiers in O(H^2)–O(H^3) queries without Test-Time Training over a structured hypothesis class.
- **Golowich et al. · 9 Mar 2026** · [Theorems 3.2 and 3.6, pp. 6–7, p. 6](<https://arxiv.org/pdf/2603.07887v1#page=6>) — Achieves Õ(H^2) total work in O(H) parallel depth via Sequential Monte Carlo under average-case χ^2 verifier error without TTT class adaptation.
- **Golowich et al. · 9 Jun 2026** · [Theorems 1.1, 1.2, and 4.12, pp. 7–8, and Problems 1.4–1.5, pp. 8–9, p. 7](<https://arxiv.org/pdf/2606.11437v1#page=7>) — Proves the tight Ω(n^2 / log^2 n) non-TTT lower bound and first TTT separation Õ(n log |F|) vs. Ω̃(√(log |F|)), explicitly posing Problems 1.4 and 1.5 as open.

Unrestricted-class counting-to-sampling bounds without hypothesis structure F, algorithms that enumerate all elements of F rather than calling an optimization oracle, or linear-regression TTT separations do not settle Problems 1.4 and 1.5.

## Source

Noah Golowich, Ankur Moitra, Dhruv Rohatgi · [The Power of Test-Time Training for Approximate Sampling](<https://arxiv.org/pdf/2606.11437v1#page=8>) · arXiv 2606.11437v1 · Section 1.4, Problems 1.4–1.5, pp. 8–9, and Theorems 1.1, 1.2, and 4.12, pp. 7–8.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-799) · [All questions](../../../README.md)
