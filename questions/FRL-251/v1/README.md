# Can online prediction lose less as the angular gap narrows?

FRL-251 · Revision 1 · Open question · Posed 26 Jun 2026 · [FrontierRL](https://frontierrltheory.com/questions/frl-251.html)

Representation learning › Spectral prediction · Bounded linear sequences · Cumulative squared error

A predictor can use a short history even when the hidden state is high-dimensional. The loss bound grows as the permitted frequencies fill more of the unit circle.

## Formulation

Consider the noiseless scalar-input, scalar-output system hₜ=Ahₜ₋₁+Buₜ, yₜ=Chₜ, from a zero initial state. The learner sees uₜ before predicting yₜ and sees yₜ afterward. The matrices are unknown and their dimensions are unrestricted. Every input has magnitude at most one and every output has magnitude at most Y≥1. The transition is diagonalizable as A=PΛP⁻¹. Its eigenvalues lie in the unit disk with an angular gap of width 2δ centered on the negative real axis, for δ between zero and π, excluding both endpoints. Write κ=‖P‖₂‖P⁻¹‖₂ and L=1+T(1+κ‖C‖₂‖B‖₂). Allow the forecaster the horizon T, the gap δ and bounds on Y and L.

$$
\sum_{t=1}^T(\widehat y_t-y_t)^2=O\!\left(Y^2\delta^{-a}\log^b(2TYL)\right),\qquad 0\le a<4
$$

Can one improve the fourth power of the inverse angular gap while keeping polylogarithmic dependence on the horizon and no separate hidden-dimension term? The display makes that aim concrete with universal exponents a and b. The learner receives bounds as a convention that allows the same tuning information as the established forecaster.

## What the evidence establishes

- **Marsden & Hazan · 26 Jun 2026** · [Corollary 2, p. 10](<https://arxiv.org/pdf/2605.08390v2#page=10>) — Second-order online regression gives cumulative squared loss of order Y²δ⁻⁴ log²(TYL) using a raw history window of order δ⁻² log(TL).
- **Hazan & Marsden · 8 May 2026** · [Theorem 5.1 and Corollary 5.2, p. 7](<https://arxiv.org/pdf/2601.22400v2#page=7>) — A sector-adapted filter basis controls cumulative prediction loss through the sector width and a supplied bound on input memory. It needs that memory parameter in addition to the angle.
- **Hazan & Marsden · 8 May 2026** · [Theorem A.1, p. 11](<https://arxiv.org/pdf/2601.22400v2#page=11>) — A cyclic autonomous system forces linear-in-dimension expected loss for any online predictor over its first cycle. The initial hidden state is random and unknown.
- **Ran-Milo et al. · 5 Nov 2026** · [Theorem 22 and Definition 1 on p. 3, p. 28](<https://arxiv.org/pdf/2607.02050v3#page=28>) — A later bound for bounded outputs pays for a count of difficult eigenmodes. That count can grow with hidden dimension even if all the modes lie in the permitted sector.

The target is total squared prediction loss from a zero initial state with observed inputs. A raw-window length bound or an autonomous system with an unknown initial state uses a different criterion or information pattern.

## Source

Annie Marsden, Elad Hazan · [The Power of Second Order Methods for Sequence Preconditioning](<https://arxiv.org/pdf/2605.08390v2#page=4>) · arXiv 2605.08390v2 · Section 1.2, Tightness and the Role of the Angular Gap, p. 4.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-251) · [All questions](../../../README.md)
