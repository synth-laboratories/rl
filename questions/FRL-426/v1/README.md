# Can ordinary Laplace smoothing predict the next state at the optimal rate?

FRL-426 · Revision 1 · Open question · Posed 26 Jun 2021 · [FrontierRL](https://frontierrltheory.com/questions/frl-426.html)

Markov chains › Next-state prediction · One stationary trajectory · Expected KL loss

A rule based on transition counts needs only a table of counts to predict what comes next. The optimal error rate is attainable by averaging predictions from many different suffixes of the trajectory. Is that averaging necessary?

## Formulation

Observe one trajectory X₁,…,Xₙ from an unknown time-homogeneous Markov chain on k known states, with row-stochastic matrix M and an unknown stationary initial law π satisfying πM=π. No mixing or irreducibility assumption is imposed. For each pair of states i,j let Nᵢⱼ count transitions from i to j among the n−1 observed transitions, and let Nᵢ=ΣⱼNᵢⱼ. The usual Laplace predictor assigns probability p̂⁺¹(j|Xₙ)=(N_{Xₙ,j}+1)/(N_{Xₙ}+k). Its risk is the expected forward Kullback–Leibler divergence from the true next-state law M(·|Xₙ) to the predictor, with expectation taken over the trajectory. Consider all k≥3 with k≤√n/C for a sufficiently large universal C.

$$
\sup_{M,\,\pi M=\pi}\mathbb E_{\pi,M}D_{\rm KL}(M(\cdot\mid X_n)\Vert\widehat p^{+1})=O\!\left(\frac{k^2}{n}\log\frac{n}{k^2}\right)
$$

Do universal constants C≥2 and positive C₀ exist such that the displayed bound holds with multiplicative constant C₀ for all integers n,k with 3≤k≤√n/C? This is the known minimax rate among unrestricted predictors in that range. The authors also pose the variant with another fixed positive smoothing constant c.

## What the evidence establishes

- **Han et al. · 27 Jan 2023** · [Theorem 1 and Remark 1, p. 2](<https://par.nsf.gov/servlets/purl/10539616#page=2>) — The minimax rate has matching bounds without mixing assumptions. An average of Laplace predictors from all suffix lengths attains it.
- **Han et al. · 27 Jan 2023** · [Theorem 3, p. 3](<https://par.nsf.gov/servlets/purl/10539616#page=3>) — Ordinary Laplace smoothing attains the smaller O(k²/n) risk for irreducible reversible chains with sufficiently large absolute spectral gap.
- **Han & Wu · Feb 2026** · [Theorem III.9, p. 9](<https://yanjunhan2021.github.io/paper/BITS.pdf#page=9>) — The 2026 tutorial gives a stronger sufficient condition for the same O(k²/n) risk of the add-one rule, with k at least of order log(n) log log(n) and an absolute spectral gap at least of order log²(n)/k.
- **Mourtada · 25 Feb 2026** · [Theorems 2.1–2.2, pp. 9–11, p. 11](<https://ems.press/content/serial-article-files/52576?nt=1#page=11>) — Sharp high-probability relative-entropy bounds establish the Laplace rule’s optimality among confidence-independent estimators for independent draws from one discrete law. Those draws are not the trajectory-dependent samples used to estimate its terminal transition row.

Stationary initialization is assumed, even though the stationary law is unknown. Allowing arbitrary initialization or averaging cumulative prediction losses changes the problem.

## Source

Yanjun Han, Soham Jana, Yihong Wu · [Optimal Prediction of Markov Chains With and Without Spectral Gap](<https://par.nsf.gov/servlets/purl/10539616#page=2>) · IEEE Transactions on Information Theory 69(6) · Remark 1, after Equation (6), p. 2.

[Original formulation · 2021 preprint, p. 3](<https://arxiv.org/pdf/2106.13947v1#page=3>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-426) · [All questions](../../../README.md)
