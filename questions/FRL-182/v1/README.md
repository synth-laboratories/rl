# Does Zig-Zag sampling attain its limiting rate on Student-t targets?

FRL-182 · Revision 1 · Open question · Posed 1 Nov 2021 · [FrontierRL](https://frontierrltheory.com/questions/frl-182.html)

Markov chains › Subgeometric Markov mixing · One-dimensional Student-t target · Total variation rate

A one-dimensional fixed-speed sampler converges at every polynomial rate below a sharp threshold on Student-t targets. Does it attain the threshold itself?

## Formulation

For positive ν, let U(x)=(ν+1) log(1+x²/ν)/2 be the potential of the Student-t distribution πν on the real line. The Zig-Zag process Zₜ=(Xₜ,Vₜ) moves at speed Vₜ∈{−1,+1} and flips Vₜ at rate max(VₜU′(Xₜ),0)+r(Xₜ). The refresh rate r is nonnegative and Lebesgue integrable on the real line, with r(x)/|U′(x)|→0 as |x|→∞. The invariant law μν is πν times the uniform law on the two speeds. Write Pₜ(z,·) for its law starting from state z=(x,v).

$$
\forall z\ \exists M(z)<\infty\ \forall t\ge 1:\quad \|P_t(z,\cdot)-\mu_\nu\|_{\mathrm{TV}}\le M(z)t^{-\nu}
$$

Does the bound hold for every positive ν and admissible refresh rate, including zero refresh? The multiplier may depend on ν, the refresh rate and the starting state. Taking t≥1 is equivalent to a large-time bound.

## What the evidence establishes

- **Vasdekis & Roberts · 1 Nov 2021** · [Corollary 1, p. 6](<https://arxiv.org/pdf/2106.11357v2#page=6>) — Every positive exponent below ν is attainable in the upper bound. A lower bound of order t raised to −ν from (0,+1) rules out all larger exponents.
- **Gao et al. · 13 Nov 2026** · [Theorem 6.2 and Cauchy discussion on p. 17, p. 16](<https://arxiv.org/pdf/2611.18548v1#page=16>) — For second-order lifts under weak-flow inequalities, a polynomial lower bound on the base diffusion’s L² convergence profile limits the rate of the lift. The Cauchy example conjectures an L² rate and reports χ² measurements from a Gaussian initial law.
- **Brešar & Mijatović · 4 Aug 2026** · [Theorem 3.1, p. 6](<https://arxiv.org/pdf/2608.04284v1#page=6>) — Under the tail and kernel conditions of Theorem 3.1, the discrete-time diffeomorphic contraction sampler has a uniform geometric total-variation bound, including for polynomial-tailed targets.

The question concerns fixed-start total variation under the given velocity rule. The oscillation-normalized L² profile and χ² decay from a Gaussian initial law are separate quantities.

## Source

Giorgos Vasdekis, Gareth O. Roberts · [A Note on the Polynomial Ergodicity of the One-Dimensional Zig-Zag process](<https://arxiv.org/pdf/2106.11357v2#page=6>) · arXiv 2106.11357v2 · Section 2, paragraph following Corollary 1, p. 6.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-182) · [All questions](../../../README.md)
