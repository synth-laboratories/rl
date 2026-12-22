# Can tempered feasibility testing remove its extra dimension penalty?

FRL-354 · Revision 1 · Open question · Posed 21 Jun 2024 · [FrontierRL](https://frontierrltheory.com/questions/frl-354.html)

Exploration › Safe exploration · Linear constraint feedback · Anytime deviation

A sequential test can learn whether an unknown system of linear constraints has a feasible action. The variant designed for light stopping-time tails has a larger dimension penalty when the system is feasible.

## Formulation

Let X be a known nonempty compact subset of the unit ball in R^d, and A an unknown m×d matrix with rows of norm at most one. After choosing x_t in X, observe S_t=A x_t+ζ_t, where ζ_t is centered with moment generating function bounded by exp(||λ||²/2) at all λ, conditional on all past feedback and current choices. Let Γ=max_x min_i (Ax)_i and assume Γ is positive. Set V_t=I+∑_{s=1}^{t−1}x_s x_s^T and Â_t=(∑_{s=1}^{t−1}S_s x_s^T)V_t^{-1}. Choose x_t maximizing min_i(Â_t x)_i+sqrt(t/d)||x||²_{V_t^{-1}}+sqrt(d)||x||_{V_t^{-1}}, and i_t minimizing (Â_t x_t)_i, before observing feedback. Set Z_t=∑_{s≤t}(S_s)_{i_s}, continuing the selection rule for all t.

$$
\Pr(\forall t\ge1:\ Z_t\ge t\Gamma-C\sqrt{dt}\log^{3/2}(et)(\sqrt d+\log(8m/\delta)))\ge1-\delta
$$

Does there exist a universal C for every such feasible instance and each δ in (0,1/2)? The authors ask whether the feasible-case deviation can be reduced to the rate proved on the infeasible side. The formula uses that dimension, confidence and log-time dependence, absorbing the iterated-logarithm term. Compactness, fixed measurable ties and log(et) at small t are editorial conventions. A positive answer would support a light-tailed stopping bound with a quadratic dimension term for fixed confidence, up to logarithms.

## What the evidence establishes

- **Gangrade et al. · Jul 2024** · [Theorem 8 and Lemma 9, p. 6](<https://raw.githubusercontent.com/mlresearch/v235/main/assets/gangrade24a/gangrade24a.pdf#page=6>) — The original optimistic-greedy test has a quadratic-in-d mean sample bound up to logarithms.
- **Gangrade et al. · Jul 2024** · [Theorem 10, p. 7](<https://raw.githubusercontent.com/mlresearch/v235/main/assets/gangrade24a/gangrade24a.pdf#page=7>) — The established stopping-time tail bound for the original rule is polynomial in the inverse failure probability.
- **Gangrade et al. · Jul 2024** · [Lemma 11 and Theorem 12, p. 7](<https://raw.githubusercontent.com/mlresearch/v235/main/assets/gangrade24a/gangrade24a.pdf#page=7>) — The tempered rule gives a light-tailed stopping time at a cubic dimension cost, while its already-proved infeasible-case deviation has a smaller dimension dependence.
- **Gangrade et al. · Jul 2025** · [Theorem 9, p. 8](<https://raw.githubusercontent.com/mlresearch/v267/main/assets/gangrade25a/gangrade25a.pdf#page=8>) — A later Thompson-based algorithm finds a point with nearly maximal safety margin or rejects infeasibility. On convex action sets it is computationally efficient, with a high-probability sample bound cubic in dimension when log(m/δ) is small relative to d.

The question fixes the tempered action and statistic rules and asks for the feasible-side deviation of the continued sequence, before imposing a stopping boundary.

## Source

Aditya Gangrade, Aditya Gopalan, Venkatesh Saligrama, Clayton Scott · [Testing the Feasibility of Linear Programs with Bandit Feedback](<https://raw.githubusercontent.com/mlresearch/v235/main/assets/gangrade24a/gangrade24a.pdf#page=8>) · ICML 2024 · Section 3.4, discussion after Theorem 12, p. 8.

[Original formulation · June 2024 preprint, p. 11](<https://arxiv.org/pdf/2406.15648v1#page=11>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-354) · [All questions](../../../README.md)
