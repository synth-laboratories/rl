# Does an arbitrary start make the next state harder to predict?

FRL-204 · Revision 1 · Open question · Posed 26 Jun 2021 · [FrontierRL](https://frontierrltheory.com/questions/frl-204.html)

Markov chains › Sequential prediction · One observed chain · Last-step KL risk

From one trajectory, a learner must predict the state immediately after its last observation. Can it match the sharp accuracy guarantee for a stationary start when the chain can begin anywhere?

## Formulation

Observe the first n states of one time-homogeneous Markov chain on k known states. Its row-stochastic matrix M and initial distribution μ are unknown. The starting distribution can be any law on the state set, including a point mass. There is no quantitative mixing or reversibility assumption. After seeing X₁ through Xₙ, a predictor outputs a distribution for Xₙ₊₁. Measure expected forward Kullback–Leibler divergence from the true transition row M(Xₙ, ·) to that prediction, averaging over the trajectory. Take the worst case over both M and μ and the infimum over all predictors. Use the source’s regime 3 ≤ k ≤ √n/C for a universal constant C.

$$
\inf_{\widehat p}\sup_{\mu,M}\mathbb E_{\mu,M}D_{\rm KL}\!\left(M(X_n,\cdot)\,\|\,\widehat p(X_{1:n})\right)\asymp \frac{k^2}{n}\log\frac{n}{k^2}.
$$

Does the same order hold uniformly over all initial laws? The stationary lower bound already applies because stationary starts are among those laws.

## What the evidence establishes

- **Han et al. · 27 Jan 2023** · [Theorem 1, p. 2](<https://par.nsf.gov/servlets/purl/10539616#page=2>) — From a stationary start, the minimax next-state risk is of order (k²/n) log(n/k²) without a spectral-gap condition. The stationary lower bound holds even for reversible irreducible chains.
- **Han et al. · 27 Jan 2023** · [Lemma 7, p. 7](<https://par.nsf.gov/servlets/purl/10539616#page=7>) — The smoothed coding distribution controls total log loss relative to the source over the whole sequence, including for nonstationary starts. The paper’s conversion to risk at the last observation uses stationarity.
- **Hao et al. · Dec 2018** · [Theorem 1, p. 3](<https://proceedings.neurips.cc/paper_files/paper/2018/file/d34ab169b70c9dcd35e62896010cd9ff-Paper.pdf#page=3>) — An earlier lower bound of order k log log(n)/n already holds for the uniform initial law. Han, Jana and Wu identify an implicit mixing condition in the earlier stated prediction upper bound (IEEE p. 2).
- **Han et al. · 30 Jun 2024** · [Theorem 1.1, p. 3](<https://proceedings.mlr.press/v247/han24a/han24a.pdf#page=3>) — The upper bound extends to next-symbol prediction from a stationary hidden chain, with dependence on the observation alphabet and without a mixing condition.

A changing transition matrix, cumulative online loss, or prediction of a randomly chosen transition changes the model or performance criterion.

## Source

Yanjun Han, Soham Jana, Yihong Wu · [Optimal Prediction of Markov Chains With and Without Spectral Gap](<https://par.nsf.gov/servlets/purl/10539616#page=33>) · IEEE Transactions on Information Theory 69(6) · Section VII, Other Related Open Questions, Stationarity, p. 33.

[Original formulation · June 2021 preprint, p. 37](<https://arxiv.org/pdf/2106.13947v1#page=37>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-204) · [All questions](../../../README.md)
