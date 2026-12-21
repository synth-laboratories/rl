# Can a policy oracle learn at the square-root rate from duels alone?

FRL-118 · Revision 1 · Open question · Posed 24 Nov 2021 · [FrontierRL](https://frontierrltheory.com/questions/frl-118.html)

Learning theory › Contextual dueling bandits · One pair per context · Fixed-policy regret

At each game situation, a learner gets one judgment comparing two available moves. Can it keep up with the best fixed policy when it can search a large policy class and has no model of the judge's preferences?

## Formulation

Fix K≥2 actions, T rounds, and a finite, evaluable class Π of N deterministic policies. Contexts xₜ are independent draws from an unknown distribution. At each context there is an arbitrary unknown skew-symmetric preference matrix M(xₜ) with entries in [−1,1]. The learner sees xₜ, selects (aₜ,bₜ), and receives one binary comparison favoring aₜ with probability (1+M(xₜ)_{aₜ,bₜ})/2. An offline oracle returns a policy minimizing the sum of supplied action costs on supplied contexts. Regret compares both chosen actions to the same policy selected in hindsight.

$$
\mathbb E\max_{\pi\in\Pi}\frac12\sum_{t=1}^T\big(M(x_t)_{\pi(x_t),a_t}+M(x_t)_{\pi(x_t),b_t}\big)\le\widetilde O(\sqrt{KT\log(2N)})
$$

Can an algorithm attain this rate with polynomially many oracle calls and polynomial overhead in T, K and log(2N), counting policy evaluation as one operation? The expected-regret convention and the K and N dependence use the established statistical rate to specify the authors’ question about square-root growth in T.

## What the evidence establishes

- **Dudík et al. · 26 Jun 2015** · [Theorem 2 and following paragraph, p. 7](<https://proceedings.mlr.press/v40/Dudik15.pdf#page=7>) — Two bandit learners playing against each other achieve the statistical square-root rate for fixed-policy regret, with time and space proportional to the number of policies.
- **Dudík et al. · 26 Jun 2015** · [Theorem 5, p. 10](<https://proceedings.mlr.press/v40/Dudik15.pdf#page=10>) — A cost-sensitive classification oracle allows polynomial running time with only logarithmic dependence on the policy count, and explore-then-exploit regret grows as T to the two-thirds power.
- **Saha & Krishnamurthy · Mar 2022** · [Proposition 4, p. 14](<https://proceedings.mlr.press/v167/saha22a/saha22a.pdf#page=14>) — An algorithm that maintains simultaneous relative estimates of population regret for every policy can incur near-linear regret. The lower bound applies to that estimation requirement.
- **Saha & Schapire · Dec 2025** · [Theorem 5 and Corollary 6, p. 7](<https://papers.neurips.cc/paper_files/paper/2025/file/d64efbf45d8aa17835829492f040a7c7-Paper-Conference.pdf#page=7>) — An offline oracle for fitting preference matrices attains square-root best-response regret for finite preference-model classes under realizability.

A separate hindsight best response in every round is a stronger comparator and can impose a linear regret cost in the agnostic setting.

## Source

Aadirupa Saha, Akshay Krishnamurthy · [Efficient and Optimal Algorithms for Contextual Dueling Bandits under Realizability](<https://proceedings.mlr.press/v167/saha22a/saha22a.pdf#page=13>) · ALT 2022 · PMLR 167 · Section 5, first three paragraphs, p. 13.

[Original formulation · 2021 preprint, Section 5, p. 12](<https://arxiv.org/pdf/2111.12306v1#page=12>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-118) · [All questions](../../../README.md)
