# What is the sharp sample cost of n-step temporal-difference prediction?

FRL-439 · Revision 1 · Open question · Posed May 2022 · [FrontierRL](https://frontierrltheory.com/questions/frl-439.html)

Learning theory › Temporal difference learning · Single on-policy trajectory · Expected Euclidean error

How many actual transitions does a value learner need when it waits for n rewards before bootstrapping? Upper bounds describe a trade-off in backup length, but paired lower bounds are needed to determine the sharp effect of changing n.

## Formulation

Use finite discounted on-policy prediction with d≥1 states, a fixed stationary policy π, deterministic rewards R(s,a) in [0,1], and discount γ∈(0,1). Let M(d,p,τ) be these problems whose policy-induced state chain is irreducible and aperiodic, with stationary probabilities at least p with p in (0,1/d] and total-variation mixing time at threshold 1/4 at most the integer τ≥1. A single trajectory from an arbitrary start supplies overlapping updates for integer n≥1. From V₀=0, update only Sₖ by Vₖ₊₁(Sₖ)=(1−η)Vₖ(Sₖ)+η(Σᵢ₌₀ⁿ⁻¹ γⁱR(Sₖ₊ᵢ,Aₖ₊ᵢ)+γⁿVₖ(Sₖ₊ₙ)). Here η∈(0,1] is constant, and an integer T≥n observed transitions permits T−n+1 updates. Use expected unweighted Euclidean distance to V^π and accuracy ε in (0,1).

$$
N_*(n,\gamma,\epsilon,d,p,\tau)=\inf_{0<\eta\le1}\inf\{T\ge n:\sup_{M,S_0}\mathbb E_M\|V_{T-n+1}-V^\pi\|_2\le\epsilon\}
$$

Determine the order of N* up to logarithmic factors, with explicit dependence on n, γ, ε, d, p and τ. The inner supremum covers the chain class M(d,p,τ) and every initial state. The step can use these public bounds and the accuracy but cannot be tuned to the particular unknown MDP. The class, initialization and transition count are editorial conventions for the matching-lower-bound request applied to the source’s on-policy n-step recursion. A sharp result may first improve the historical upper bound.

## What the evidence establishes

- **Chen et al. · 4 Sept 2023** · [Theorem 3.5 and Corollary 3.6, p. 17](<https://arxiv.org/pdf/2102.01567v4#page=17>) — Theorem 3.5 is an explicit constant-step Euclidean mean-square bound containing tη+n, where tη is mixing time at tolerance η. Corollary 3.6 gives an expected-norm sample bound featuring n/(1−γⁿ)², suppressing mixing constants. It exhibits a backup-length trade-off without a corresponding lower bound for the recursion.
- **Duan & Wainwright · 7 Nov 2022** · [Theorem 2 and Section 4.3, p. 22](<https://arxiv.org/pdf/2211.03899v1#page=22>) — For regularized kernel least-squares multi-step TD estimates from one trajectory, suitably chosen look-ahead weights attain matching minimax bounds under specified approximation and mixing conditions. Those batch estimates differ from the incremental last iterate here.
- **Peng · 9 Oct 2026** · [Corollary 3.2, p. 8](<https://arxiv.org/pdf/2609.38880v2#page=8>) — For one-step asynchronous TD prediction with decreasing stepsizes, the sufficient transition count in sup norm has statistical term of order H³/(pε²), up to logarithms, and additive mixing term τ/p, with H=1/(1−γ). Corollary 8.4 on p. 34 matches this in its stated parameter regimes. This advances the n=1 endpoint for a different norm and stepsize schedule.
- **Mandal & Bhatnagar · 17 Jul 2024** · [Theorem 3, p. 17](<https://arxiv.org/pdf/2303.07068v5#page=17>) — A two-timescale zeroth-order algorithm to adapt n for a given problem has an asymptotic differential-inclusion convergence guarantee. It optimizes an RMSE criterion with fixed TD step size and does not give sharp sample costs of the underlying recursion for each n.

The question concerns the ordinary overlapping incremental n-step update and a last-iterate Euclidean error criterion; a batch least-squares solution, variance reduction or a policy-control algorithm changes the estimator.

## Source

Zaiwei Chen, Siva Theja Maguluri · [Non-Asymptotic Convergence of Stochastic Iterative Algorithms: A Lyapunov Framework](<https://arxiv.org/pdf/2605.31309v1#page=14>) · arXiv 2605.31309v1 · Section 3.2, concluding paragraph, p. 14.

[Original precise lower-bound question · Chen's PhD dissertation, May 2022, §6.6, PDF p. 141](<https://repository.gatech.edu/bitstreams/224cfe46-7014-41ed-85dd-2d82a393d62d/download#page=141>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-439) · [All questions](../../../README.md)
