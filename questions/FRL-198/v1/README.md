# Can a learner under Markov noise get a tighter error bound at every step?

FRL-198 · Revision 1 · Open question · Posed 20 May 2026 · [FrontierRL](https://frontierrltheory.com/questions/frl-198.html)

Markov chains › Time-uniform concentration · Markov-driven harmonic updates · Anytime squared error

A time-uniform bound controls the error even when a learner is stopped after inspecting its trajectory. With Markov noise and harmonic steps, the current guarantee carries a logarithmic cost in the iteration count.

## Formulation

Start at deterministic x₀≠x*. Update xₖ₊₁ = xₖ + a(F(xₖ,Sₖ)+Zₖ−xₖ)/(k+h). The finite Markov chain S is irreducible and aperiodic. The entire bounded noise sequence Z is independent of S and has conditional mean zero given past S and Z. Write F̄ for the stationary mean with unique fixed point x*. Adopt the growth and Lipschitz Poisson conditions of Assumptions 1–3, with A₁ bounding the linear growth of F−F̄ and A₃ that of F̄−x*. Assume A₁+A₃ is strictly below one. Use the quadratic norm bounds and smooth Lyapunov drift in Assumption 4. Fix harmonic parameters a and h as in Assumption 5 independently of confidence. Measure squared error in the source norm over all k≥1 on one event.

$$
\Pr\!\left(\forall k\ge1:\ \|x_k-x^\star\|_c^2\le C\frac{\log(1/\delta)+1+g(k)}{k+h}\right)\ge1-\delta,\quad g(k)=o(\log k)
$$

The authors ask to improve the logarithmic time penalty. This formulation asks for one nonnegative sublogarithmic function g and a finite C that work for every confidence level δ in (0,1) on a fixed instance and schedule. The logarithmic dependence on confidence is retained.

## What the evidence establishes

- **Agrawal et al. · 20 May 2026** · [Theorem 2.1, Equation (16) and Remark 3, p. 11](<https://arxiv.org/pdf/2605.20999v1#page=11>) — When A₁+A₃ is below one, the squared error is of order log(k/δ)/k on one event. The authors point to the law of the iterated logarithm for empirical means as a time-uniform benchmark.
- **Pham et al. · 23 Nov 2025** · [Theorem 2, p. 11](<https://arxiv.org/pdf/2511.18273v1#page=11>) — For a fixed harmonic schedule, their construction uses an iterated-logarithm penalty under one-step conditional drift and noise conditions. The Markov update has separate Poisson regularity assumptions.
- **Qian et al. · Nov 2026** · [Theorem 4, p. 6](<https://www.jmlr.org/papers/volume27/24-2075/24-2075.pdf#page=6>) — Another Markov-noise guarantee holds over all times for a log-damped harmonic schedule, whose squared-error rate decays more slowly than an inverse power of time.
- **Bonnerjee & Ramdas · 30 Oct 2026** · [Theorem 4.1, p. 24](<https://arxiv.org/pdf/2610.23570v2#page=24>) — A data-dependent envelope controls linear TD prediction error whenever the update noise satisfies the stated conditional tail bound. Extending the construction to Markov noise is left open.

The same harmonic schedule must support every confidence level and the bound must hold simultaneously at every iteration.

## Source

Shubhada Agrawal, Siva Theja Maguluri, Martin Zubeldia · [Concentration of General Stochastic Approximation Under Heavy-Tailed Markovian Noise](<https://arxiv.org/pdf/2605.20999v1#page=11>) · arXiv 2605.20999v1 · Section 2.2, Remark 3 following Theorem 2.1, p. 11.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-198) · [All questions](../../../README.md)
