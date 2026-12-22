# Does logarithmic control regret need a quadratic dimension factor when the state matrix is known?

FRL-405 · Revision 1 · Conjecture · Posed 29 Sept 2021 · [FrontierRL](https://frontierrltheory.com/questions/frl-405.html)

Learning theory › Adaptive linear control · Known state dynamics · Expected regret

If the state matrix is known and the optimal feedback naturally excites every control direction, regret can grow logarithmically in time. Jedra and Proutiere conjecture sharp scaling in the state and input dimensions as well.

## Formulation

Observe one trajectory x(t+1)=Ax(t)+Bu(t)+w(t), starting from x(0)=0, with d state coordinates, m control coordinates, 1≤m≤d, and iid N(0,I_d) noise. A is revealed and B is unknown. The cost is ||x(t)||²+||u(t)||². For each instance give the learner a stabilizing gain K0. Let K* and P* be the optimal stationary feedback gain and Riccati matrix. Fix dimension-independent constants C≥1 and μ in (0,1] and require ||A||, ||B||, ||K0||, ||P*||, and Σ_{j≥0}||(A+BK0)^j|| ≤ C, with λ_min(K*K*ᵀ)≥μ². Call this class C_(d,m). The learner chooses controls causally, knows the fixed bounds C and μ, and is given the actual A and K0. Define R_T as the cumulative cost over t=0,…,T−1 minus T times the true optimal infinite-horizon average cost.

$$
\liminf_{T\to\infty}\frac{\inf_\pi\sup_{(A,B,K_0)\in\mathcal C_{d,m}}\mathbb E[R_T(\pi)]}{\log T}\ge\frac{c\,d(d+m)}{[\log(edm)]^q}
$$

Do some absolute positive constants C, μ and c and q≥0 give the inequality for all sufficiently large d and every 1≤m≤d? This asks about the conjectured dimension dependence in the asymptotic minimax logarithmic coefficient. The noise law, cost normalization, uniform condition bounds, and taking T to infinity first are editorial choices. The infimum is over causal policies which may use T, A and K0.

## What the evidence establishes

- **Cassel et al. · Jul 2020** · [Theorem 2, p. 2](<https://proceedings.mlr.press/v119/cassel20a/cassel20a.pdf#page=2>) — When A is given and K*K*ᵀ is uniformly positive definite, expected regret grows at most as log²(T), with a polynomial system- and dimension-dependent coefficient.
- **Jedra & Proutiere · Mar 2022** · [Theorem 3, p. 5](<https://proceedings.mlr.press/v151/jedra22a/jedra22a.pdf#page=5>) — The certainty-equivalent learner improves this to a leading term of order d(d+m) log(T) up to dimension logarithms and fixed system factors, plus a horizon-independent term.
- **Liu · 29 Sept 2026** · [Corollary 3, p. 9](<https://arxiv.org/pdf/2609.37063v1#page=9>) — Under controller identifiability, nonsingular A and a nonzero optimal-gain derivative, sufficiently small fixed neighborhoods about a known nominal model have matching logarithmic local minimax regret. The comparison constants depend on that model.
- **Lee et al. · Jul 2024** · [Theorem 3, p. 7](<https://proceedings.mlr.press/v242/lee24a/lee24a.pdf#page=7>) — A structured certainty-equivalent learner with a supplied dynamics basis and excitation condition gives logarithm-squared expected regret at zero misspecification, with polynomial dimension and system factors.

Degenerate optimal feedback, an unknown state matrix, or a neighborhood shrinking with T gives a different regret question.

## Source

Yassir Jedra, Alexandre Proutiere · [Minimal Expected Regret in Linear Quadratic Control](<https://proceedings.mlr.press/v151/jedra22a/jedra22a.pdf#page=2>) · AISTATS 2022 · Introduction, Scenario III, p. 2.

[Original formulation · 2021 preprint, p. 2](<https://arxiv.org/pdf/2109.14429v1#page=2>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-405) · [All questions](../../../README.md)
