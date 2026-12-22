# How large is next-state prediction error when the chain has too many states?

FRL-427 · Revision 1 · Conjecture · Posed 26 Jun 2021 · [FrontierRL](https://frontierrltheory.com/questions/frl-427.html)

Markov chains › Next-state prediction · Large state space · Minimax KL risk

Accurate next-state prediction is possible with a sample much larger than the square of the number of states. What is the sharp prediction error when the available trajectory is shorter than this scale?

## Formulation

Observe X₁,…,Xₙ from an unknown time-homogeneous k-state Markov chain with stochastic transition matrix M. The unknown initial law π is stationary, so πM=π. A predictor maps the observed trajectory to a distribution p̂ on the k possible states. Define Rₖ,ₙ to be the infimum over all such predictors of the supremum over every pair (π,M) of the expected forward Kullback–Leibler divergence from M(·|Xₙ) to p̂. There is no assumption on irreducibility, stationary mass or spectral gap. Consider growing k and n with k/√n tending to infinity. The predictor knows k and n, but has no other observations or access to the chain.

$$
R_{k,n}=\Theta\!\left(\log\frac{k^2}{n}\right)\qquad(k/\sqrt n\to\infty)
$$

Do universal positive constants c and C, a sufficiently large fixed u and an integer n₀ exist such that for all n≥n₀ and k≥u√n, the minimax risk is between c and C times log(k²/n)? The source conjectures an analogous order for universal compression and explicitly states the anticipated corresponding order for single-step prediction as k becomes much larger than √n.

## What the evidence establishes

- **Han et al. · 27 Jan 2023** · [Section VII(a), p. 33](<https://par.nsf.gov/servlets/purl/10539616#page=33>) — The risk is bounded away from zero beyond the quadratic sample scale, while the uniform next-state predictor guarantees risk at most log k. These bounds leave room for growth when the state space is very large.
- **Han et al. · 27 Jan 2023** · [Theorem 1, p. 2](<https://par.nsf.gov/servlets/purl/10539616#page=2>) — In the opposite range 3≤k≤√n/C, the sharp minimax risk is of order (k²/n) log(n/k²).
- **Tatwawadi et al. · 5 May 2018** · [Corollary 1, p. 5](<https://arxiv.org/pdf/1805.01355v2#page=5>) — For universal compression, the per-symbol minimax redundancy already has a quadratic sample threshold for convergence to zero, even in classes containing chains with relaxation time close to one.
- **Han et al. · 27 Jan 2023** · [Equation (11), p. 4](<https://par.nsf.gov/servlets/purl/10539616#page=4>) — The authors reduce the conditional prediction risk to upper and lower bounds involving minimax compression redundancy for general and symmetric stationary chains, respectively.

The target is the loss on the next state at the end of the trajectory. Estimating the whole transition matrix or predicting an independent state from the stationary distribution has a different risk.

## Source

Yanjun Han, Soham Jana, Yihong Wu · [Optimal Prediction of Markov Chains With and Without Spectral Gap](<https://par.nsf.gov/servlets/purl/10539616#page=33>) · IEEE Transactions on Information Theory 69(6) · Section VII(a), Very large state space, p. 33.

[Original formulation · 2021 preprint, p. 37](<https://arxiv.org/pdf/2106.13947v1#page=37>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-427) · [All questions](../../../README.md)
