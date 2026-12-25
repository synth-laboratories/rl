# Can the log|M| radius gap between upper and lower bounds in the Constrained Decision-Estimation Coefficient be eliminated?

FRL-610 · Revision 1 · Open question · Adapted from the formulation of 19 Jan 2023 · [FrontierRL](https://frontierrltheory.com/questions/frl-610.html)

Learning theory › Interactive decision making · General model classes · Constrained DEC radius gap

The Constrained Decision-Estimation Coefficient nearly characterizes minimax regret for general interactive decision making, but upper bounds evaluate it at Hellinger radius √(Est_H(T)/T) while lower bounds evaluate it at radius 1/√T. Can this log|M| radius gap be closed?

## Formulation

Let M be a finite (or bounded-complexity) class of structured interactive decision-making models (bandits or episodic MDPs) with decision space Π, observation space O, and bounded rewards in [0,1]. For reference model M̄ and radius positive ε, let dec^c_ε(M, M̄) = inf_{p∈Δ(Π)} sup_{M∈M : 𝔼_{π~p}[D_H²(M(π), M̄(π))] ≤ ε²} 𝔼_{π~p}[f^M(π_M) − f^M(π)] be the Constrained DEC, and let Est_H(T) be the minimax online Hellinger estimation error (scaling as log|M| for finite classes).

$$
T\,\mathrm{dec}^c_{\varepsilon_1}(\mathcal{M}) \lesssim \mathfrak{M}(\mathcal{M},T) \lesssim T\,\mathrm{dec}^c_{\varepsilon_2}(\mathcal{M}),\quad \varepsilon_1\asymp T^{-1/2},\ \varepsilon_2\asymp \sqrt{\mathrm{Est}_H(T)/T}.
$$

Determine whether the gap between the lower-bound radius ε_lo ≍ 1/√T and upper-bound radius ε_hi ≍ √(Est_H(T)/T) in the Constrained DEC characterization of minimax regret can be eliminated (or characterize precisely when it is unavoidable via a refined complexity measure).

## What the evidence establishes

- **Foster et al. · 11 Jul 2023** · [Section 1, pp. 4–8, and Theorem 3.1, p. 6](<https://arxiv.org/pdf/2112.13487v3#page=6>) — Introduces the offset Decision-Estimation Coefficient and establishes general upper and lower bounds for interactive decision making.
- **Foster et al. · 19 Jan 2023** · [Section 1.3, p. 5, and Theorems 2.1–2.2, p. 5](<https://arxiv.org/pdf/2301.08215v1#page=5>) — Introduces the Constrained DEC and proves matching bounds up to the Hellinger radius mismatch between 1/√T and √(Est_H(T)/T), leaving closing this gap open.

The question concerns finite-horizon minimax expected regret over arbitrary interactive model classes M with no structural assumptions beyond bounded rewards. Specific classes such as tabular MDPs where dec^c scales linearly in ε already match up to √(log|M|).

## Source

Dylan J. Foster, Noah Golowich, Yanjun Han · [Tight Guarantees for Interactive Decision Making with the Decision-Estimation Coefficient](<https://arxiv.org/pdf/2301.08215v1#page=5>) · arXiv 2301.08215v1 · Section 1.3, p. 5, and Section 2.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-610) · [All questions](../../../README.md)
