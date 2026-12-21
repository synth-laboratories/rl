# Do two reset points minimize mean Brownian search time?

FRL-138 · Revision 1 · Conjecture · Posed 22 May 2025 · [FrontierRL](https://frontierrltheory.com/questions/frl-138.html)

Planning › Stochastic restart · Brownian search · Mean first passage

A searcher looking for a hidden target on a line can return to its starting point at a rate that depends on its position. For one family of target distributions, the authors propose concentrating all optional resets at two symmetric positions.

## Formulation

A Brownian searcher with generator ∂²/∂x² starts at zero in [−1,1] and instantaneously returns to zero on hitting either endpoint or on an optional reset. A hidden target is drawn once and stays fixed, with density p_a(y) = ay² + (4−3a)y⁴ + (7/30)(8a−9)y⁶ on [−1,1]. Take a strictly between a_c and (117+√8169)/23, where a_c is the onset of a negative first variation at zero optional resetting. A reset profile r consists of a bounded nonnegative Borel rate and finitely many nonnegative interior point masses. An atom supplies its hazard per unit of Brownian local time at that point, with local time normalized as the density of elapsed occupation time. Let τ_a[r] be the expected time to first reach the target.

$$
\exists q>0,\ b\in(0,1):\quad \tau_a[q(\delta_{-b}+\delta_b)]=\inf_r\tau_a[r]
$$

For each admissible a above the threshold, do two equal reset masses attain the global minimum over the stated profiles, allowing asymmetric profiles? The competitor class and local-time normalization specify an editorial interpretation of the authors' narrow-window limit.

## What the evidence establishes

- **García-Valladares et al. · 5 Feb 2026** · [Section V, Equation 19 and first variation, p. 7](<https://arxiv.org/pdf/2505.16626v2#page=7>) — Above the threshold the first variation at zero interior resetting is negative somewhere. Some interior resetting improves on a searcher that only resets at the endpoints.
- **García-Valladares et al. · 5 Feb 2026** · [Section V, Equation 20 and Figure 7, p. 8](<https://arxiv.org/pdf/2505.16626v2#page=8>) — For the symmetric two-atom family the mean search time is an explicit function of the atom position and intensity. The authors report a nonnegative first variation at the fitted profile and agreement with numerical searches on several grids.
- **Pinsky · 3 Dec 2018** · [Section 7, Proposition 4, p. 24](<https://arxiv.org/pdf/1805.00320v4#page=24>) — An earlier formula evaluates mean hitting time for Brownian search with mandatory resets at the walls and a continuous nonnegative interior reset rate. It evaluates fixed profiles and leaves their optimization over position open.
- **Evans & Majumdar · 24 Jul 2011** · [Sections 3.1–3.2, discussion around Equation 37, p. 10](<https://arxiv.org/pdf/1107.4225v2#page=10>) — On the full line with a known target, a window around the starting position where resetting is switched off can improve on constant-rate resetting.

Allowing the reset rule to depend on the explored range changes the available controls, as does drawing a fresh target after each reset.

## Source

Gregorio García-Valladares, Antonio Prados, Alessandro Manacorda, Carlos A. Plata · [How target distributions shape optimal stochastic resetting](<https://arxiv.org/pdf/2505.16626v2#page=8>) · arXiv 2505.16626v2 · Section V, Equation 20 and Figure 7, following Equation 19 on p. 7, p. 8.

[Original two-point assertion · arXiv 2505.16626v1, supplement p. 15](<https://arxiv.org/pdf/2505.16626v1#page=15>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-138) · [All questions](../../../README.md)
