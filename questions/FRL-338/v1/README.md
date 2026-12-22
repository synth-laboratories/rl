# Can Thompson-style sampling achieve all three regret criteria for exponential-family bandits?

FRL-338 · Revision 1 · Open question · Posed 7 Jun 2022 · [FrontierRL](https://frontierrltheory.com/questions/frl-338.html)

Exploration › Stochastic bandit regret · Exponential-family rewards · Three regret criteria

Sampling-based bandit policies can achieve exact large-horizon regret constants and minimax rates. Can one sampling rule also match the logarithmic finite-time guarantee of UCB on every instance?

## Formulation

Consider K ≥ 2 stochastic arms, each a fixed distribution from the same known one-dimensional canonical exponential family, with independent IID reward streams. Its density is pθ(x)=exp(xθ−b(θ)+c(x)), with a twice continuously differentiable log-partition function b and variance b″(θ) in (0,V] for a known finite V throughout the parameter domain. Arm i has unknown mean μᵢ and gap Δᵢ=μ*−μᵢ. Write kl(u,v) for the family’s KL divergence in mean coordinates and Rμ(T) for expected regret. After pulling each arm once, a rule draws independent scores from the same designed law P(m,s,K) using the respective empirical mean m and count s. Play a maximizing arm using a fixed tie rule.

$$
R_\mu(T)=O\!\left(\sum_{\Delta_i>0}\Delta_i+\min\left\{\sqrt{VKT},\sum_{\Delta_i>0}V\log(T)/\Delta_i\right\}\right)
$$

For each family, does one horizon-independent rule obey the stated bound for all instances and T≥K, with a constant independent of K, T and the means, while also satisfying lim as T→∞ of Rμ(T)/log T = Σ_{i:Δᵢ≠0} Δᵢ/kl(μᵢ,μ*) on every fixed instance? The variance normalization and score-law structure follow the authors’ Theorems 4.2 and 5.1 and Algorithm 1. The fixed score tie rule is editorial.

## What the evidence establishes

- **Jin et al. · Nov 2022** · [Theorem 4.2; Table 1, p. 3, p. 8](<https://papers.neurips.cc/paper_files/paper/2022/file/fb23cf87a9e04d7677b73c47acd060ef-Paper-Conference.pdf#page=8>) — ExpTS meets the sub-UCB and asymptotic criteria. Its proven worst-case guarantee has an extra square root of log K.
- **Jin et al. · Nov 2022** · [Theorem 5.1, p. 10](<https://papers.neurips.cc/paper_files/paper/2022/file/fb23cf87a9e04d7677b73c47acd060ef-Paper-Conference.pdf#page=10>) — ExpTS+ removes the logarithmic factor from minimax regret while keeping the asymptotic constant. The final paper’s Table 1 and Theorem 5.1 still leave sub-UCB unestablished for this rule. The preprint asks for a sampling distribution satisfying all three criteria.
- **Jin et al. · Jul 2023** · [Theorem 2.1 and Remark 2.3, p. 4](<https://proceedings.mlr.press/v202/jin23b/jin23b.pdf#page=4>) — The ε-TS policy gives minimax and asymptotically optimal expected regret for Gaussian, Bernoulli, Poisson and Gamma rewards at ε=1/K. Its theorem leaves the simultaneous sub-UCB bound at this parameter unestablished.
- **Qin et al. · 4 Nov 2026** · [Corollaries 3–4, Corollary 2 on p. 8, and discussion, p. 9](<https://arxiv.org/pdf/2502.14379v3#page=9>) — Exp-KL-MS in the November 2026 revision achieves asymptotic and sub-UCB guarantees with an extra square root of log K in its proven minimax ratio. The authors explicitly leave a constant minimax ratio alongside sub-UCB open for this rule.

A Gaussian-only guarantee or coupled confidence rule would impose a different scope.

## Source

Tianyuan Jin, Pan Xu, Xiaokui Xiao, Anima Anandkumar · [Finite-Time Regret of Thompson Sampling Algorithms for Exponential Family Multi-Armed Bandits](<https://arxiv.org/pdf/2206.03520v1#page=13>) · arXiv 2206.03520v1 · Section 6, Conclusions, p. 13.

[Original formulation · 2022 preprint, p. 13](<https://arxiv.org/pdf/2206.03520v1#page=13>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-338) · [All questions](../../../README.md)
