# Can random historical bandit data yield a sharp exploration lower bound?

FRL-470 · Revision 1 · Open question · Posed 15 Oct 2026 · [FrontierRL](https://frontierrltheory.com/questions/frl-470.html)

Exploration › Bandit transfer learning · Adaptive historical feedback · Expected suboptimal pulls

Historical samples can reduce the need to explore a poor action. If earlier sampling decisions depend on rewards, how does the random quantity of evidence affect the necessary online pulls?

## Formulation

Two K-arm bandits have independent potential reward streams with fixed target laws νₖ and source laws ν′ₖ on [0,1], all means below 1. The tested target has unique best arm 1. The anytime learner receives an arm-labelled multiset from an unknown nonanticipating source policy run for a deterministic length f(T). The source process is independent of the target environment and uses its own observations and randomness. Write Nₖ(T) for target pulls and N′ₖ for historical counts, which may depend on source rewards. Assume each absolute mean discrepancy |μₖ−μ′ₖ| is strictly below a known positive Lₖ. Require consistency over every pair with discrepancies at most Lₖ, including ties, and every prior policy. For each suboptimal k and every positive b, this means E[Nₖ(T)]=o(T^b). Fix suboptimal a with μ′ₐ strictly below μ₁−Lₐ and limsup E[N′ₐ]/log T finite. Let I=Kinf(νₐ,μ₁) and J=Kinf(ν′ₐ,μ₁−Lₐ), where Kinf(ν,x) is the infimum of KL(ν∥ρ) over laws ρ on [0,1] with mean strictly between x and 1.

$$
I\,\mathbb E[N_a(T)]\ge\mathbb E[(\log T-JN'_a)_+]-o(\log T)
$$

For every such fixed pair of reward laws, source sampling rule, deterministic source-length function f and consistent target algorithm, does the displayed bound hold as T tends to infinity? Expectations average both games and their strategies. Historical counts can vary with T. The positive part is inside the expectation. The authors ask whether the gap between their upper and lower bounds persists without count regularity and suggest that conditional consistency may be useful. Here the lower bound is an editorial specification of that question using the strict source-mean case, logarithmic mean-count condition and unconditional consistency class of Theorem 2(i). Consistency on tied instances is explicit in this formulation. The unique tested optimum follows Section 3.1.

## What the evidence establishes

- **Prevost et al. · 15 Oct 2026** · [Theorem 2(i), pp. 8–10, p. 8](<https://arxiv.org/pdf/2610.21582v1#page=8>) — The lower bound compares asymptotic rates through the liminf of a truncated expression using the expected prior count. The subsequent discussion highlights the loss of count-distribution information.
- **Prevost et al. · 15 Oct 2026** · [Theorem 3(i), p. 12](<https://arxiv.org/pdf/2610.21582v1#page=12>) — On strict discrepancy instances, KL-UCB-Transfer attains the expected-positive-part upper bound with a sublogarithmic remainder. This theorem applies to the named algorithm on the strict class.
- **Prevost et al. · 15 Oct 2026** · [Proposition 4, p. 12](<https://arxiv.org/pdf/2610.21582v1#page=12>) — The lower and upper bounds agree when the expected absolute deviation of the prior count from its mean is sublogarithmic, away from the equality of the adjusted source mean and the target optimum.
- **Prevost et al. · Dec 2025** · [Theorem 6, with Corollary 4 on p. 5, p. 6](<https://raw.githubusercontent.com/mlresearch/v304/main/assets/prevost26a/prevost26a.pdf#page=6>) — For predetermined prior counts of independent Gaussian samples with known variances, a transfer index matches the asymptotic exploration bound.

Deterministic historical counts, the boundary μ′ₐ=μ₁−Lₐ, or additional conditional consistency assumptions give different versions of the problem.

## Source

Adrien Prevost, Timothee Mathieu, Waris Radji, Odalric-Ambrym Maillard · [Transfer Learning in Bandits from Unknown Adaptive Policies: Problem-Dependent Lower and Upper Bounds](<https://arxiv.org/pdf/2610.21582v1#page=18>) · arXiv 2610.21582v1 · Section 10, Sections 4.2 and 6, p. 18.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-470) · [All questions](../../../README.md)
