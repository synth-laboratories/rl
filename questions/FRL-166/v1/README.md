# Can a finite-state generator match a static prediction codebook?

FRL-166 · Revision 1 · Open question · Posed 10 Nov 2026 · [FrontierRL](https://frontierrltheory.com/questions/frl-166.html)

Representation learning › Predictive state compression · Known hidden Markov source · Total generation KL

A codebook approximates the next-symbol probabilities of a hidden Markov model. A generator also needs to update its memory after each observed or sampled symbol.

## Formulation

Take a known stationary two-state hidden Markov source P on a finite alphabet with positive transition and emission probabilities, distinct transition rows and distinct emission laws. Assume its belief maps are conformal contractions with the strong open set condition and a stationary Gibbs law. Write μ for the law of the next-symbol probability vector given the infinite past. A generator starts from a fixed label in a set of at most K labels, reads a prefix once, then samples a continuation. It uses the same deterministic label update for both observed and sampled symbols. The clock is free. Write Q for its conditional continuation law, and D_K(μ) for the least expected squared total-variation distortion of a static K-point codebook.

$$
\sup_{t\ge 0}\mathbb E_P D_{\mathrm{KL}}\!\left(P(Y_{t+1:t+T}\mid Y_{1:t})\,\Vert\,Q_{t,Z_t}\right)\le C_P T\,\mathcal D_K(\mu)
$$

For each such source, do there exist constants C_P and K₀ such that for every K ≥ K₀ and every positive integer T, some generator meets the bound? The machine may depend on K and T. The loss is forward KL for all T symbols, averaged over source histories and uniform over start times. The constant-factor target and two-state case give a precise version of the authors’ broader question about attaining the conformal quantization rate.

## What the evidence establishes

- **Feng & Meng · 10 Nov 2026** · [Theorems 4.2(ii) and 4.3, pp. 11–12, p. 11](<https://arxiv.org/pdf/2611.13760v1#page=11>) — The worst-start-time expected total KL is at least twice the horizon times the stationary codebook distortion. In the two-state case a recursively rounded filter guarantees total KL of order T/K² for large K.
- **Kesseböhmer et al. · 23 Nov 2022** · [Corollary 1.12, p. 7](<https://arxiv.org/pdf/2205.15776v2#page=7>) — For Gibbs measures of finite conformal systems, the static quantization dimension can be read from the Rényi spectrum. This identifies a static exponent even in the presence of overlaps.
- **Wieck-Sosa & Shalizi · 17 Nov 2026** · [Theorem 1, p. 4](<https://arxiv.org/pdf/2609.38524v4#page=4>) — An exactly one-step sufficient state with a recursive update preserves the entire future law. The result permits continuous-valued states and does not supply a finite-state approximation rate.

Private state randomness or a fixed per-symbol error allowance changes the memory question. Sampling the output remains allowed here.

## Source

Pengbin Feng, Chunlei Meng · [Recursive memory for prediction and generation](<https://arxiv.org/pdf/2611.13760v1#page=20>) · arXiv 2611.13760v1 · Section 6.4, paragraph on conformal systems, p. 20.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-166) · [All questions](../../../README.md)
