# Can a controller learn without seeing the strength of a disturbance?

FRL-029 · Revision 1 · Open question · Posed 3 Jun 2024 · [FrontierRL](https://frontierrltheory.com/questions/frl-029.html)

Partial observability › Online control · Population dynamics · Regret

A controller sees the population shares after each shock. How much does it lose if it never learns what fraction of the population the shock replaced?

## Formulation

The state xₜ is a probability vector in d dimensions. A and B are known column-stochastic matrices. After observing xₜ the controller chooses a nonnegative vector uₜ with total mass aₜ in a fixed interval within [0,1]. It then sees the entire convex cost cₜ, which is L-Lipschitz in the sum of the state and action ℓ₁ distances. The costs, shock sizes γₜ in [0,1] and distributions wₜ are fixed in advance. Neither shock sizes nor shock distributions are reported.

$$
x_{t+1}=(1-\gamma_t)[(1-a_t)Ax_t+Bu_t]+\gamma_t w_t
$$

Without observing either shock component, can a deterministic controller still attain the regret bound of Theorem 7, of order Lτ⁷ᐟ²√(dT) up to logarithms in T, in time polynomial in d and T? Compare with the best fixed rule u = Kx on its own trajectory from the same start under the same shocks and costs. Each nonnegative K has a common allowed column mass a, and (1 − a)A + BK mixes from every start to within 1/4 in ℓ₁ of its unique stationary law by time τ.

## What the evidence establishes

- **Golowich et al. · Dec 2024** · [Theorem 7, p. 7](<https://proceedings.neurips.cc/paper_files/paper/2024/file/ca4f6e86453e4b117dd3263792053cf5-Paper-Conference.pdf#page=7>) — With observed shock strengths, GPC-Simplex achieves regret of order Lτ⁷ᐟ²√(dT) up to logarithmic factors. Appendix B on page 14 retains the question.
- **Lu et al. · 19 Feb 2025** · [Interaction protocol, step 2, p. 2](<https://arxiv.org/pdf/2502.14079v1#page=2>) — A later formulation gives the controller a partial observation of the state together with the disturbance strength. That feedback still reveals the quantity at issue.
- **Minasyan et al. · 16 Feb 2022** · [Theorem E.1 and Assumption 4, p. 49](<https://arxiv.org/pdf/2202.07890v1#page=49>) — A different state-feedback result gives sublinear expected regret under geometric stability for unknown time-varying linear systems. Its discretization is computationally expensive and its rate is slower.

The authors ask whether the observation assumption can go. This version keeps the rate and runtime of Theorem 7. Use its computational model with known d, L, T, τ and control interval and a nonempty comparator class. No population totals are supplied.

## Source

Noah Golowich, Elad Hazan, Zhou Lu, Dhruv Rohatgi, Y. Jennifer Sun · [Online Control in Population Dynamics](<https://arxiv.org/pdf/2406.01799v1#page=15>) · arXiv 2406.01799v1 · Appendix B, observation model, p. 15.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-029) · [All questions](../../../README.md)
