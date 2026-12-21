# Can reversible identity testing keep its sample bound when stationary laws differ?

FRL-236 · Revision 1 · Open question · Posed 21 Oct 2021 · [FrontierRL](https://frontierrltheory.com/questions/frl-236.html)

Markov chains › Single-trajectory testing · Reversible finite Markov chains · Spectral-radius distance

A simulator and a real system may spend different fractions of time in the same states. Can a single fixed-policy trajectory detect a transition mismatch with a budget set by the simulator’s least visited state?

## Formulation

The tester knows the transition matrix P̄ of an irreducible reversible Markov chain on d states. It observes one trajectory of fixed length m from an unknown irreducible reversible P on the same states, with arbitrary initial state and without resets. Write π and π̄ for the stationary laws and π̄* for the smallest mass under π̄. For ε in (0,1), distinguish equality from a distance of at least ε with success probability at least 3/5 in each promised case. The distance is one minus the spectral radius of the matrix with entries √(Pᵢⱼ P̄ᵢⱼ). The tester receives no bound on the unknown chain’s mixing time, and π may differ arbitrarily from π̄.

$$
m= \widetilde O\!\left(\frac{1}{\varepsilon^4\bar\pi_*}\right)\quad\text{for }P=\bar P\ \text{vs.}\ 1-\rho\!\left((\sqrt{P_{ij}\bar P_{ij}})_{ij}\right)\ge\varepsilon
$$

Fried and Wolfer ask whether the stationary-closeness assumption can be dropped. The displayed bound makes explicit an editorial reading of that question. Can a polynomial-time tester retain the sample bound of Theorem 3.1 up to logarithmic factors? Known tests without closeness can use larger budgets involving reference hitting or mixing times.

## What the evidence establishes

- **Fried & Wolfer · 3 May 2022** · [Theorem 3.1, p. 2](<https://proceedings.mlr.press/v151/fried22a/fried22a.pdf#page=2>) — A polynomial-time tester achieves the displayed bound when each stationary mass ratio π(i)/π̄(i) differs from one by at most ε/2.
- **Fried & Wolfer · 3 May 2022** · [Remark 3.2(3), p. 2](<https://proceedings.mlr.press/v151/fried22a/fried22a.pdf#page=2>) — If both mixing times are bounded by a supplied T, thinning the path yields a tester using order Td/ε steps up to logarithmic factors, without a stationary-closeness requirement.
- **Wolfer & Watanabe · 16 Feb 2023** · [Theorem 3.1 and assumptions (A.1)–(B.2), with the denominator dependence on p. 5, p. 3](<https://arxiv.org/pdf/2302.08059v1#page=3>) — A reduction to symmetric chains preserves the test distance with shared transition support and one common rational stationary law. The analyzed bound scales with the denominator of that law.
- **Wolfer & Kontorovich · Aug 2020** · [Theorem 4.1 and Remark 4.1, using Lemma 8.1 and Remark 8.1 on p. 8, p. 3](<https://proceedings.mlr.press/v108/wolfer20a/wolfer20a.pdf#page=3>) — For an ergodic reference, a rowwise test also handles spectral separation by a metric reduction. Its budget uses the maximum of a reference-mixing term and a term with the square root of the state count.

The target is a fixed-budget spectral-distance guarantee that depends polynomially only on the tolerance and the smallest reference stationary mass.

## Source

Sela Fried, Geoffrey Wolfer · [Identity Testing of Reversible Markov Chains](<https://proceedings.mlr.press/v151/fried22a/fried22a.pdf#page=9>) · AISTATS 2022 · Section 8, final paragraph, with Theorem 3.1 on p. 2 and Definition 4.2 on p. 4, p. 9.

[Original removal question · arXiv v2, p. 13](<https://arxiv.org/pdf/2105.06347v2#page=13>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-236) · [All questions](../../../README.md)
