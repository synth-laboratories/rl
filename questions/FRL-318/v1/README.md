# What is the exact regret-tail exponent for bounded nonparametric bandits?

FRL-318 · Revision 1 · Open question · Posed 16 Apr 2026 · [FrontierRL](https://frontierrltheory.com/questions/frl-318.html)

Learning theory › Regret distributions · Bounded stochastic bandit · Large-deviation exponent

An algorithm can have optimal mean regret while rare runs incur much more. A recent paper determines exact tail exponents for known finite reward alphabets but leaves a gap for arbitrary bounded distributions.

## Formulation

Take two arms with independent sequences of independent, identically distributed rewards whose unknown laws ν₁ and ν₂ belong to L, the class of all probability laws on [0,1]. Their means μ₁ and μ₂ lie strictly between zero and one, with μ₁ larger. The learner knows L and pulls each arm once. After t total pulls it selects the arm with largest index, the supremum of x satisfying KLinf(ν̂ₐ,x) at most (log t+log log t)/Nₐ(t), using a fixed tie order. Here ν̂ₐ is its empirical law and Nₐ(t) its pull count. Define KLinf(q,x) as the infimum of KL(q,v) over v∈L with mean at least x. For γ∈(0,1), let Dγ(T)=[(log T)^(1+γ),(1−γ)T]. Let c be the infimum of KL(q,ν₁)/KLinf(q,μ₂) over q∈L with mean strictly below μ₂. Use natural logarithms.

$$
\lim_{T\to\infty}\inf_{x\in D_\gamma(T)}\frac{\log\Pr(N_2(T)>x)}{\log x}=-c
$$

Does the formula hold for every such pair of laws and every γ∈(0,1)? Probability is over rewards and the prescribed learning rule. The two-arm restriction, fixed tie order and choice of the bounded-class lower-bound endpoint specify a precise reading of the authors’ open gap, with their order of infimum and limit. The exponent may be minus infinity, with log zero interpreted as minus infinity.

## What the evidence establishes

- **Panda & Agrawal · 16 Apr 2026** · [Theorem 4.1, equation (5), p. 5](<https://arxiv.org/pdf/2604.14876v1#page=5>) — For algorithms that attain the expected logarithmic regret coefficient over the given model class, the paper establishes a lower bound on the log-tail ratio in terms of the displayed KL ratio.
- **Panda & Agrawal · 16 Apr 2026** · [Theorem 4.5 and Corollary 4.7, p. 7](<https://arxiv.org/pdf/2604.14876v1#page=7>) — KLinf-UCB for bounded support has a general upper bound with exponent −1 for the second-best arm, which need not equal the instance-specific lower-bound exponent.
- **Panda & Agrawal · 16 Apr 2026** · [Theorem 5.1, p. 8](<https://arxiv.org/pdf/2604.14876v1#page=8>) — When the learner knows a finite reward alphabet, the corresponding KLinf-UCB rule exactly matches the model-specific exponent.
- **Fan & Glynn · 12 Nov 2024** · [Theorem 2, equation (18), p. 16](<https://arxiv.org/pdf/2109.13595v8#page=16>) — Classical KL-UCB with a specified one-parameter exponential-family model attains a matching exponent, uniformly over thresholds in this deviation window.

The learner uses the entire bounded-support class in the index, even when the particular true reward law has a finite support.

## Source

Subhodip Panda, Shubhada Agrawal · [Regret Tail Characterization of Optimal Bandit Algorithms with Generic Rewards](<https://arxiv.org/pdf/2604.14876v1#page=7>) · arXiv 2604.14876v1 · Section 4.3 after Corollary 4.8 and Section 6, p. 8, p. 7.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-318) · [All questions](../../../README.md)
