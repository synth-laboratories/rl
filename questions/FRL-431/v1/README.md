# Does minimax-optimal Sequential Halving retain its instance-dependent error rate?

FRL-431 · Revision 1 · Open question · Posed 30 Oct 2022 · [FrontierRL](https://frontierrltheory.com/questions/frl-431.html)

Exploration › Sequential elimination · Fixed-budget bandits · ε-error probability

Changing the stage budgets in Sequential Halving removes logarithmic factors from its worst-case simple regret. The authors ask whether that very schedule also preserves the fine-grained advantages of the original algorithm when many arms are good.

## Formulation

Let n=2^d≥2 arms have unknown means μ_i∈[0,1] and independent rewards with 1-sub-Gaussian centered noise. Given budget T≥81n, start with every arm surviving. At stage l=1,…,d, take floor((T/(81n))(16/9)^{l−1}l) new samples of each surviving arm and retain exactly the half with largest stage empirical means, breaking ties in a fixed order. Return the final surviving arm J_T. For analysis sort μ_1≥⋯≥μ_n and put Δ_i=μ_1−μ_i, g(x)=# {i: Δ_i≤x}. For ε∈(0,1) with g(ε)≠n, define M(ε) as the maximum of i/Δ_i² over i from g(ε)+1 to n, and H_2(ε)=M(ε)/g(ε/2). The learner is given neither ε nor the gaps.

$$
\Pr(\mu_1-\mu_{J_T}>\varepsilon)\le\exp\!\left(-\frac{cT}{H_2(\varepsilon)(\log(2n))^q}\right)
$$

Do universal c,C strictly positive and q≥0 give this bound whenever T≥max{81n,C M(ε)(log(2n))^q}, for every instance and ε as specified? The polylogarithmic convention explicitly allows losses in powers of log(2n). Restricting to powers of two and taking T≥81n ensure complete halvings with positive integer stage budgets. Fixed tie-breaking is editorial.

## What the evidence establishes

- **Zhao et al. · Jul 2023** · [Theorem 1, p. 4](<https://proceedings.mlr.press/v202/zhao23g/zhao23g.pdf#page=4>) — The classical Sequential Halving schedule, which allocates approximately the same total budget per stage, attains an instance-sensitive error exponent of this form.
- **Zhao et al. · Jul 2023** · [Theorem 11, p. 30](<https://proceedings.mlr.press/v202/zhao23g/zhao23g.pdf#page=30>) — Option 2 gives an error exponent of order ε²T/n when T exceeds a universal constant times n/ε², without a logarithmic arm-count penalty, and hence optimal-order expected simple regret.
- **Carpentier & Locatelli · Jun 2016** · [Abstract and statement of lower bound, p. 1](<https://proceedings.mlr.press/v49/carpentier16.pdf#page=1>) — In ordinary exact best-arm identification a logarithmic arm-count penalty can be unavoidable for instance-dependent error exponents. This is a restriction on general attainable rates, with no claim specifically about Option 2 or positive ε.

Changing the per-stage allocation or choosing a different pure-exploration algorithm changes the question even when the worst-case simple regret is the same.

## Source

Yao Zhao, Connor James Stephens, Csaba Szepesvári, Kwang-Sung Jun · [Revisiting Simple Regret: Fast Rates for Returning a Good Arm](<https://proceedings.mlr.press/v202/zhao23g/zhao23g.pdf#page=30>) · ICML 2023 · PMLR 202 · Appendix B.12, Option 2 question, p. 30.

[Original formulation · October 2022 preprint, p. 19](<https://arxiv.org/pdf/2210.16913v1#page=19>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-431) · [All questions](../../../README.md)
