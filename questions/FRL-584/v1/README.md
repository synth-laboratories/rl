# Can a shared Transformer critic attain the per-prompt regret rate?

FRL-584 · Revision 1 · Open question · Adapted from the formulation of 6 Oct 2026 · [FrontierRL](https://frontierrltheory.com/questions/frl-584.html)

Learning theory › Active reward queries · Noisy prefix averages from exogenous prompts · Expected final policy regret

A learner sees a fresh prompt and can ask a noisy verifier about one prefix of its response. Can a critic trained jointly across prompts attain the regret rate suggested by the lower bound?

## Formulation

Use the hierarchical reward family in Definition 1 and Assumption 2. Fix the known structural parameters, including response dimension d, Hölder exponent α, smoothness bound λ at least the threshold Λα,d in equation (86), and level-weight exponent γ greater than one. Each prompt has its own unknown reward primitives. The prompts share unknown zoom depths and known weights proportional to i⁻ᵞ. Each query receives a fresh independent uniform prompt among M prompts, generates one response from its current Gibbs actor and queries one dyadic prefix cube containing that response. The oracle returns the uniform average of true reward over that cube plus noise. Conditional on the past, the prompt and the queried cube, the noise has mean zero and is σ-sub-Gaussian for a fixed known positive σ. The learner cannot choose or reject prompts. Use the zero-regularization branch of Algorithm 1 with lookahead one, the prescribed mask, clipping width two and no refinement. In each fresh batch fit one exact unweighted least-squares critic on all records, including early stops, over the full windowed Transformer class in Appendix D.1 with input length dH+3 for H exploration iterations. Use the same class throughout each run and return the last Gibbs actor, with positive actor temperature. Permit retuning the class size, batch schedule and mask and temperature constants within those rules, with a fixed measurable tie rule for the least-squares fit.

$$
\sup_{f,\mathsf{N}}\mathbb{E}_{f,\mathsf{N}}\mathcal{R}_0(\widehat{P})\le C[\log(e+n+M)]^a(n/M)^{-(\gamma-1)/(2\gamma+1)}
$$

Do finite positive C and finite nonnegative a depending only on the fixed structural parameters and σ, and a tuning rule depending only on those parameters and M and n, give this bound for every M≥1 and every budget n≥M raised to the power 2+d/(2α)? The tuning rule must use at most n queries. The supremum ranges over the stated rewards and conditional noise laws. The expected loss averages, over uniform prompts and training randomness, the difference between maximum true reward and the reward of the returned policy.

## What the evidence establishes

- **Nishikawa & Suzuki · 6 Oct 2026** · [Theorem 3 and equation (7), p. 7. See also Appendix D.1, p. 35., p. 7](<https://arxiv.org/pdf/2610.08561v1#page=7>) — The preprint’s tuning achieves the displayed inverse-budget exponent with effective budget n divided by M raised to the power 2+d/(2α), up to logarithms.
- **Nishikawa & Suzuki · 6 Oct 2026** · [Theorem 4, equation (11) and the following comparison, p. 8., p. 8](<https://arxiv.org/pdf/2610.08561v1#page=8>) — For fixed positive noise and λ at least Λα,d, the minimax lower bound under the same feedback protocol has effective budget n/M and the displayed exponent. It applies even with unrestricted learners.
- **Nishikawa & Suzuki · 6 Jul 2026** · [Section 5.2, Theorem 10 and Lemma 11, PDF p. 8., p. 8](<https://raw.githubusercontent.com/mlresearch/v306/main/assets/nishikawa26a/nishikawa26a.pdf#page=8>) — The ICML result bounds inference-time regret for a multistep procedure with noisy point evaluations of complete responses and Besov regularity.

The authors ask to improve the dependence on the number of prompts. This version fixes zero target regularization, one pooled fit per fresh batch and the original upper bound’s budget range. Each prefix query costs one unit. Separate prompt-specific fits and prompt selection change the question.

## Source

Naoki Nishikawa, Taiji Suzuki · [Reinforcement Learning for Hierarchical Reasoning Rewards: Minimax-Optimal Rates with Transformers](<https://arxiv.org/pdf/2610.08561v1#page=10>) · arXiv 2610.08561v1 · Section 6, Limitations and Future Work, p. 10. Theorems 3–4 and the comparison appear on pp. 7–8.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-584) · [All questions](../../../README.md)
