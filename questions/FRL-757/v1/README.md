# What is the exact minimal coverage condition and minimax sample complexity for offline alignment under general non-transitive preferences?

FRL-757 · Revision 1 · Open question · Adapted from the formulation of 18 Jul 2024 · [FrontierRL](https://frontierrltheory.com/questions/frl-757.html)

Learning theory › Minimal coverage for offline non-transitive alignment · Offline contextual alignment under general skew-symmetric preferences · Necessary and sufficient coverage functional C_tight and minimax duality gap

Under Bradley–Terry preferences, χ²-Preference Optimization attains optimal offline rates under single-policy concentrability alone, whereas for general non-transitive preferences single-policy concentrability is provably impossible and Iterative χPO requires iterative policy-closure realizability and extra unlabeled samples. The exact minimal coverage functional and minimax sample complexity remain open.

## Formulation

Consider offline contextual alignment with prompt distribution ρ, reference policy π_ref, policy class Π, and realizable skew-symmetric general preference function ℓ*(x, a, b) = 2 P*(a ≻ b | x) − 1 in L. Given n offline preference tuples from ρ ∘ (π_ref × π_ref), the learner outputs π̂ minimizing the minimax-winner duality gap DG(π̂) = 2 max_{π in Π} ℓ*(π, π̂). Single-policy concentrability C_∞^{π_MW} fails (DG ≥ 1/6 even at C_∞^{π_MW} ≤ 2), while unilateral concentrability C_uni suffices.

$$
\mathcal{R}_{\mathrm{gen}}^*(n)\asymp\Theta\Bigl(\sqrt{\frac{C_{\mathrm{tight}}(\Pi,\ell^*,\pi_{\mathrm{ref}})\log(|\Pi||\mathcal{L}|)}{n}}\Bigr),\qquad C_{\infty}^{\pi_{\mathrm{MW}}}\prec C_{\mathrm{tight}}\preceq C_{\mathrm{uni}}.
$$

Characterize the exact necessary and sufficient coverage functional C_tight(Π, ℓ*, π_ref) governing minimax offline alignment under general non-transitive preferences, and determine whether a computationally efficient regression-oracle algorithm achieves the minimax rate without extra unlabeled reference draws m or iterative mirror-descent policy-closure realizability.

## What the evidence establishes

- **Cui & Du · 14 Oct 2022** · [Theorem 3, pp. 5–6, p. 5](<https://arxiv.org/pdf/2201.03522v2#page=5>) — Proves single-strategy concentrability is insufficient and unilateral concentrability is necessary and sufficient for tabular offline two-player zero-sum Markov games.
- **Ye et al. · 11 Feb 2024** · [Section 3, pp. 6–8, p. 7](<https://arxiv.org/pdf/2402.07314v1#page=7>) — Provides pessimistic offline guarantees for KL-regularized general preferences using computationally intractable max-min confidence sets.
- **Song et al. · 16 Jul 2024** · [Section 4, Theorems 4.1–4.2, pp. 5–7, p. 5](<https://arxiv.org/pdf/2406.01462v2#page=5>) — Separates global coverage requirements of offline DPO/IPO from local KL-ball coverage of online RLHF in the reward-based preference setting.
- **Huang et al. · 18 Feb 2025** · [Theorems 7.1–7.2, pp. 18–21, and Section 8, p. 21, p. 21](<https://arxiv.org/pdf/2407.13399v3#page=21>) — Proves single-policy concentrability is impossible for offline general preferences, proves Iterative χPO bounds via best-response χ²-coverage under policy-closure realizability and m unlabeled samples, and explicitly leaves the sharp coverage characterization open.

Reward-based Bradley–Terry offline guarantees under single-policy concentrability, tabular offline zero-sum Markov game bounds without function-approximation structure, or computationally intractable KL-regularized max-min confidence-set methods do not characterize C_tight or settle oracle-efficient unregularized general-preference alignment.

## Source

Audrey Huang, Wenhao Zhan, Tengyang Xie, Jason D. Lee, Wen Sun, Akshay Krishnamurthy, Dylan J. Foster · [Correcting the Mythos of KL-Regularization: Direct Alignment without Overoptimization via χ²-Preference Optimization](<https://arxiv.org/pdf/2407.13399v3#page=21>) · ICLR 2025 · arXiv 2407.13399v3 · Sections 7.1–7.3, Theorems 7.1–7.2, pp. 18–21, and Section 8, p. 21.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-757) · [All questions](../../../README.md)
