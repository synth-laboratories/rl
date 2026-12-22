# How many noisy queries locate just some of the change points?

FRL-371 · Revision 1 · Open question · Posed 13 May 2026 · [FrontierRL](https://frontierrltheory.com/questions/frl-371.html)

Exploration › Adaptive change detection · Continuous bandit queries · Expected query count

When the goal is to locate only a few changes in a signal, a learner can choose which changes to pursue. Can its sample complexity depend on their detectability while largely avoiding the cost of resolving weaker changes?

## Formulation

An unknown right-continuous piecewise-constant function f on [0,1] has m distinct internal change points x₁*,…,xₘ* and signed nonzero jumps Δᵢ of magnitude at most one. The learner queries any xₜ in [0,1] and observes f(xₜ) plus independent identically distributed centered 1-sub-Gaussian noise. It knows a positive integer target N and parameters η and δ in (0,1/4). It knows neither m nor the jump heights or locations. A single learner must stop almost surely after τ queries and return N strictly ordered estimates x̂ⱼ satisfying the displayed probability condition for every function and allowed noise law with m≥N. The sample complexity question concerns m larger than N.

$$
\Pr(\exists i_1<\cdots<i_N:\max_{j\le N}|\hat x_j-x_{i_j}^*|\le\eta)\ge 1-\delta
$$

What is the sharp non-asymptotic instance-sensitive rate of expected query cost when only N of the m changes are required? The authors specifically ask how detection complexity can depend on detectable changes instead of the weakest local energy across all changes. Seek a uniform upper bound and matching lower bound in the sense of hard comparable environments, quantifying the dependence on the signed jumps, spacings, precision η and confidence δ, with logarithmic losses explicit. A lower bound may use Gaussian noise.

## What the evidence establishes

- **Lazzaro & Pike-Burke · Jul 2025** · [Theorem 5.7, with lower bound Theorem 5.5 on p. 7, p. 8](<https://raw.githubusercontent.com/mlresearch/v267/main/assets/lazzaro25a/lazzaro25a.pdf#page=8>) — On a fixed finite grid of actions, with separated jumps and independent unit-variance Gaussian noise, the unknown-total problem has exact asymptotic expected sample complexity eight times the sum of inverse squared magnitudes of the N largest jumps times log(1/δ), as δ tends to zero with the instance fixed.
- **Graf & Thuot · 21 Oct 2026** · [Theorem 1, p. 7](<https://arxiv.org/pdf/2605.13252v2#page=7>) — A multiscale search bounds expected queries by a detection term involving the largest inverse local energy across all m jumps, plus the sum of the inverse squared magnitudes of the N largest jumps times log(1/(δη)), up to additional logarithms. Squared local energy is squared jump size times nearest-change spacing, with spacing one for a lone jump.
- **Graf & Thuot · 21 Oct 2026** · [Theorem 2 and Corollary 1, p. 9](<https://arxiv.org/pdf/2605.13252v2#page=9>) — For N=m the authors prove lower bounds at comparable hard Gaussian instances. The expectation lower bound assumes sufficient spacing and small δ and η. They leave the lower-bound characterization for N below m open.
- **Graf & Thuot · 21 Oct 2026** · [Section 6, Optimality, p. 10](<https://arxiv.org/pdf/2605.13252v2#page=10>) — For fixed instance and precision, the authors’ continuous-domain expectation upper bound scales with log(1/δ) and the inverse-square magnitudes of the N largest jumps as δ tends to zero. The sharper joint non-asymptotic cost remains the issue.

This is adaptive spatial querying of a fixed function. In a changing online environment the learner generally cannot revisit an earlier time at will.

## Source

Maximilian Graf, Victor Thuot · [The Sample Complexity of Multiple Change Point Identification under Bandit Feedback](<https://arxiv.org/pdf/2605.13252v2#page=15>) · arXiv 2605.13252v2 · Appendix B, Optimal complexity when N is smaller than m, p. 15.

[Original formulation · May 2026 preprint, Section 6, p. 10](<https://arxiv.org/pdf/2605.13252v1#page=10>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-371) · [All questions](../../../README.md)
