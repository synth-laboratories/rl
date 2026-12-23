# How much does an evaluator’s short-term memory cost the learner?

FRL-572 · Revision 1 · Open question · Adapted from the formulation of 7 Mar 2025 · [FrontierRL](https://frontierrltheory.com/questions/frl-572.html)

Exploration › Bandits · Reported means depend on recent actions · Regret on underlying rewards

A learner's recent choices can change what its evaluator reports about the next choice. How much does an evaluator's memory cost when performance is measured by the underlying rewards?

## Formulation

The learner knows the number of arms K≥2, horizon T≥2, memory length 1≤M≤T and gap scale Δ in (0,1/4]. Each arm has an unknown stationary mean in [0,1]. The best is unique and all other means are between Δ and 2Δ below it. The learner sees an arbitrary ordered list of M initial actions with no outcomes. At round t it chooses an arm Aₜ using past actions and observations, the initial list and private randomness. Count the occurrences of Aₜ among the M actions immediately preceding this choice, including entries from the initial list. The only observation is the arm’s mean multiplied by this count divided by M, plus an independent standard normal variable. The learner cannot reset the history.

$$
V_{K,M,T,\Delta}=\inf_\pi\sup_{\mu,h_0}\mathbb{E}^\pi_{\mu,h_0}\left[\sum_{t=1}^{T}\left(\max_i\mu_i-\mu_{A_t}\right)\right].
$$

What is the order of this minimax expected regret, uniformly in K, M, T and Δ, up to universal constants and factors polynomial in log(2KT/Δ)? Take the supremum over admissible means and initial lists and the infimum over all randomized policies using only the available history. Each pull is scored by its underlying stationary mean.

## What the evidence establishes

- **Faw et al. · 7 Mar 2025** · [Theorems 4.1 and 5.2 and Corollary 5.4, pp. 7–8, and Theorem D.1, pp. 33–34, p. 8](<https://arxiv.org/pdf/2503.05662v1#page=8>) — The source nearly matches upper and lower rates under conditions on full-history weights and the instance. The lower-bound subclass uses Gaussian feedback with unit variance. Its positive initial pseudocounts never age out.
- **Awasthi et al. · Jul 2022** · [Section 2, pp. 2–3, and Theorem 1, p. 4, p. 4](<https://proceedings.mlr.press/v162/awasthi22a/awasthi22a.pdf#page=4>) — CARMAB handles frequency-dependent means with additive noise and competes against a policy evaluated under congestion. The benchmark here scores the underlying stationary means.
- **Malik et al. · Jul 2023** · [Definition 2.2 and Eq. (1), p. 3, and Theorem 3.1 and Best Arm Identification, p. 5, p. 5](<https://proceedings.mlr.press/v202/malik23a/malik23a.pdf#page=5>) — Finite-window weights and near-optimal long-run arms are already studied. Their cumulative objective uses the history-dependent incurred loss and its sequence comparator. Their identification guarantee concerns eventual arm loss.
- **Malik et al. · Jul 2022** · [Model in Section 2 and Theorems 1–2, pp. 10–11, p. 10](<https://proceedings.mlr.press/v178/malik22a/malik22a.pdf#page=10>) — Their stochastic feedback has a finite-window tally and complete policy regret bounds for history-dependent losses. The comparator sees the loss induced by its own action sequence.
- **Lattimore · 24 Feb 2016** · [Appendix F, Theorem 19, pp. 20–21, p. 20](<https://arxiv.org/pdf/1507.07880v3#page=20>) — For ordinary Gaussian arms the one-coordinate alternatives force a logarithm of the horizon relative to the cost of identifying the best arm. Each observation has the same precision in that family.

The authors propose limiting the evaluator to the last M actions. This formulation specifies a linear frequency multiplier, a revealed starting window, unit Gaussian noise, comparable gaps and the clean-regret criterion. The noise variance stays fixed even as the multiplier approaches zero.

## Source

Matthew Faw, Constantine Caramanis, Jessica Hoffmann · [On Mitigating Affinity Bias through Bandits with Evolving Biased Feedback](<https://arxiv.org/pdf/2503.05662v1#page=12>) · arXiv 2503.05662v1 · Final paragraph of Discussion and limitations, immediately before Section 6, PDF and printed p. 12. Section 2, Eq. (1) and Assumption 2.1, pp. 3–4, define the source benchmark and its full-history observation model., p. 12.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-572) · [All questions](../../../README.md)
