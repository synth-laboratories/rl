# Can a continuous curriculum make Hamming mixtures easy to learn?

FRL-492 · Revision 1 · Open question · Posed 31 Jan 2023 · [FrontierRL](https://frontierrltheory.com/questions/frl-492.html)

Learning theory › Adaptive training data · Continuous curriculum for Boolean targets · Polynomial finite-precision learning complexity

Some parity functions that are computationally hard under uniform sampling become easy to learn if training starts with biased inputs. A target can switch between two different parities as the number of positive input coordinates increases. Can changing the input bias smoothly make the entire target learnable efficiently?

## Formulation

For d binary coordinates let H(x) count the +1 entries of x and write χ_S(x) for the product of x_j over j in S, with empty product one. The unknown target is g(x)=χ_S(x) when H(x)≤a d and g(x)=χ_V(x) otherwise, where S and V are arbitrary subsets of the coordinates and a belongs to [0,1]. Choose a fully connected network with ReLU hidden units, a scalar linear output, and an initialization whose weight distribution is invariant under permutations of the inputs. Use either squared loss or hinge classification loss. At update t from 1 to T, D_t is the product of d independent signs taking value +1 with probability p_t=p₀+t(p_T−p₀)/T, for endpoints p₀,p_T in [0,1]. The update from θ_(t−1) to θ_t subtracts the learning rate times the sum of the population mean of the coordinatewise clipped per-example loss gradient and an independent Gaussian vector N(0,τ²I). The clipping interval is [−A,A], with A,τ positive and precision A/τ. A fixed convention defines derivatives at nondifferentiable points. The learner accesses target labels only through these noisy gradient updates. The final classifier thresholds the output at zero, assigning +1 at a tie. Test inputs are uniform on all sign strings.

$$
\exists C,c>0\quad N_{\rm net},\,T,\,A/\tau\le C d^c,\qquad \sup_{S,V,a}\Pr_{\rm train}\!\left(\Pr_{X\sim\mathrm{Unif}(\{\pm1\}^d)}[\widehat g(X)\ne g(X)]>1/10\right)\le 1/10.
$$

For every input dimension can one choose the architecture, invariant initialization, loss, learning rates, precision and single linear-bias schedule independently of the unknown target, with polynomial total network size N_net (all units and parameters, including fixed parameters), polynomial training steps and at most polynomial gradient precision? The probability concerns initialization and gradient noise, and the same choices must work for every hidden target in that dimension. The fixed error and failure thresholds, population-gradient protocol and ReLU and loss restrictions make this an editorial version of the authors’ first-preprint conjecture. The resource bounds count network size, updates and precision in that protocol.

## What the evidence establishes

- **Barak et al. · Nov 2022** · [Theorem 4, p. 7](<https://proceedings.neurips.cc/paper_files/paper/2022/file/884baf65392170763b27c914087bde01-Paper-Conference.pdf#page=7>) — For a pure sparse parity under uniform sampling, the authors identify a Fourier gradient gap and prove a learning guarantee for a particular two-layer MLP with symmetric sign initialization.
- **Cornacchia & Mossel · Jul 2023** · [Theorems 3.1 and 3.4 (pp. 5–6), Theorem 4.2 and Corollaries 4.5–4.6 (pp. 7–8), p. 5](<https://proceedings.mlr.press/v202/cornacchia23a/cornacchia23a.pdf#page=5>) — Two product-distribution stages suffice for polynomial-cost SGD learning of pure even-degree parities in the stated models. For a bounded number of stages and a final bias of 1/2, the paper establishes vanishing output correlation for hard Hamming mixtures under specified support-size and symmetry assumptions.
- **Abbe et al. · Dec 2023** · [Theorems 3–5 (pp. 5–7), p. 5](<https://proceedings.neurips.cc/paper_files/paper/2023/file/4c8ce3c63f6b66d6811c6d67c68e487b-Paper-Conference.pdf#page=5>) — A data distribution mixing sparse and dense inputs yields a training-step separation between sparse-first and unordered learning of pure parities by noisy gradient algorithms.
- **Abbe et al. · Jul 2023** · [Section 5.2, Algorithm 1 and experiments (pp. 8–9), p. 8](<https://proceedings.mlr.press/v202/abbe23a/abbe23a.pdf#page=8>) — The degree curriculum progressively enlarges the Hamming balls used for training on pure parities. The experiments support faster learning under this different data-access model.
- **Medvedev et al. · 12 Feb 2026** · [Theorems 4.3 and 4.5, 4.6, 4.8 (pp. 6–9), p. 6](<https://arxiv.org/pdf/2602.08907v2#page=6>) — Biased training distributions mixed with uniform or weight-based components enable efficient algorithms for noisy parity labels, including a layerwise SGD result when the parity sparsity is known. Related results handle noisy juntas via distribution shifts.

The hard class changes its label-generating parity at a Hamming-weight threshold. The finite-stage theorem addresses curricula with a fixed number of distinct biases. Sample SGD, unrestricted parity-learning algorithms, and a single mixture of input distributions have different information or scheduling assumptions.

## Source

Elisabetta Cornacchia, Elchanan Mossel · [A Mathematical Model for Curriculum Learning for Parities](<https://proceedings.mlr.press/v202/cornacchia23a/cornacchia23a.pdf#page=8>) · ICML 2023 · Section 4, conjecture immediately after Corollary 4.6, p. 8.

[Original Conjecture 1 · January 2023, p. 11](<https://arxiv.org/pdf/2301.13833v1#page=11>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-492) · [All questions](../../../README.md)
