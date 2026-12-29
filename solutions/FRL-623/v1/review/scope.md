# Scope of the formal results

## The single-rate inequality

The named result is `DensityGames.wealth_budget`. The comparator, prior and final account are given by their spectra $u,\pi,z$. The first two are probability vectors. Every prior and final account entry must be positive. Comparator entries may vanish. Tables $P,F,B_t$ carry comparator weights to the prior, final and increment eigenbases. Each table has nonnegative entries and unit row and column sums. Squared absolute overlaps of orthonormal bases have these properties. The formal result allows the tables to change every round.

Write $p_t=uB_t$ and let $x_t$ be the increment spectrum. For positive rate $\eta$, starting mass $p$, combined discount $a$ and terminal cap $c$, require
$$
 0\le b_t\le 1/2,\qquad \eta x_{tj}\ge-b_t,\qquad \sum_j z_j\le c.
$$
The input `Accumulated` is an equality for the comparator average of the final log spectrum. It adds $\log p+\log a$ and all comparator-averaged log increments to the prior log average. Each increment uses either $\log(1+\eta x)$ or $\eta x-\eta^2 x^2/(2(1-b_t))$. A separate theorem builds this equality by summing the supplied one-step log identities.

The conclusions are nonnegative relative entropy and the active-round bound
$$
 \sum_t p_t\cdot x_t\ \le\
 \frac{D+\log(c/(pa))}{\eta}
 +\eta\sum_t\frac{\sum_j p_{tj} x_{tj}^2}{2(1-b_t)}.
$$
Here $D$ uses the overlap with $\pi$. Lean proves the scalar logarithm inequality on its half-line, the variational bound with zero comparator eigenvalues and this finite instance of (7).

## Paying for a rate

`round_mass` works with any finite nonempty collection carrying positive total rate-weighted mass. The supplied trace inequality `TraceInput` bounds each next trace by the average exponential of the increment against the old account in the new basis. For matrices this comes from Golden–Thompson. The proof obtains the linear bound from that input, computes the normalized prediction and cancels the sum of first-order terms. Thus the sum of account traces cannot increase on an update. This is a separate result from the terminal-cap hypothesis in the named theorem.

`inclined`, `strict_variance`, `one_account` and `attained_budget` treat the two-dimensional example. The increment has eigenvalues $1/2,-1/2$. The pure comparator has squared overlaps $3/4,1/4$, an off-diagonal entry incompatible with commutation and a strict second-moment gap. The formal file gives a specific positive final spectrum and validates the account calculation. It also contains scalar steps for delayed entry, rate selection, clipping and discounting.

The identification of spectral sums with traces, matrix functional calculus, construction of the overlap tables from bases, Golden–Thompson itself and the matrix log update identities are in the paper. The formalization does not build the infinite family of strategies or prove their complexity or regret rates end to end.

## Further finite arguments

* **Theorems 2–3.** Finite calculations cover the tensor average given its one-coordinate and pair moments, interpolation costs and the binary betting reduction. The iterated-logarithm argument, random diagonal construction, purification, packing of states, statistical information and asymptotic minimax bounds are manuscript results.
* **Theorem 4.** The source contains finite information and change-of-law calculations, inequalities for the floored multiplier under moment hypotheses, and scalar estimates for the perturbation, determinant price and final error. Measurement designs, minimax interchange, distributional moment bounds, integrals and the uniform rate are in prose.
* **Theorems 5–6.** Given the supporting scores, the node results give normalization, contact and domination. The path and leaf arguments give the telescoping inequality and the finite change of measure. Other results concern equality on the support, coordinates of the empirical measurement and the log ratio on a spherical patch given its linear, quadratic and score bounds. They do not construct the supporting plane, prove the geometric estimates or formalize the Laplace limits and pilot experiment.
* **Section 19.** The finite second-measurement calculation gives the trace-weighted extremum under the overlap moment constraint and checks the constant-overlap case. The design comparison includes scalar estimates and a strict finite averaging inequality. Realizability by bases, the closed integrals, compactness and strict comparison over the continuum of designs are in prose.

The logarithmic game is an additional research question. Its minimax formulas do not imply an efficient implementation. Priority and human review are pending.
