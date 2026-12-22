# Can deterministic Top Two explore every arm quickly enough without forced exploration?

FRL-347 · Revision 1 · Open question · Posed 14 Jun 2024 · [FrontierRL](https://frontierrltheory.com/questions/frl-347.html)

Exploration › Best arm identification · Gaussian arms · Exploration transient

A top-two learner can balance its measurements between the current leader and its strongest challenger using a deterministic rule. Can it keep all arms well enough explored through this rule alone?

## Formulation

There are K ≥ 2 arms with independent Gaussian rewards of unknown, pairwise distinct means μ_i and unit variance. Sample each arm once. At the start of round n, let N_{n,i} and m_{n,i} be the count and empirical mean from the first n−1 pulls. Take B_n to maximize m_{n,i} and C_n to minimize (m_{n,B_n}−m_{n,j})²/[2(1/N_{n,B_n}+1/N_{n,j})] among the other arms j. The BOLD allocation pulls B_n if N_{n,B_n}² is strictly less than the sum of N_{n,j}² over all j other than B_n, and pulls C_n otherwise. Fix a deterministic tie order as a convention. Continue indefinitely without scheduled exploration. Let i* denote the true best arm. Define N_0 as the first round after which the displayed conditions hold forever, or infinity if none exists.

$$
\mathbb E_\mu[N_0]<\infty,\quad \forall n\ge N_0:\qquad \min_i N_{n,i}\ge\sqrt{n/K},\quad B_n=i^\star
$$

For every fixed instance, does the empirical-best leader become permanently correct and does every arm thereafter have a sample count of at least the square root of n/K, with finite expected time until both properties persist? This is the sufficient-exploration condition (2.22) in the thesis, specialized to its deterministic empirical-best leader, transportation-cost challenger and unit-variance Gaussian BOLD rule. N_0 is the first round at or after initialization from which both conditions persist forever, defined using the full sample path.

## What the evidence establishes

- **Chen & Ryzhov · 17 Feb 2022** · [Theorems 4.1–4.2 (pp. 17 and 19), p. 19](<https://publicationslist.org/data/ilya.ryzhov/ref-31/2021_ChRy_rates.pdf#page=19>) — All arms are sampled infinitely often and the ratio of any two sample counts has finite limit superior almost surely under regularity conditions. The full analysis permits path-dependent constants, leaving the integrability of the exploration transient without a guarantee.
- **Jourdan · 14 Jun 2024** · [Lemma 2.16, with Lemma 2.12 on p. 70, p. 72](<https://pepite-depot.univ-lille.fr/LIBRE/EDMADIS/2024/2024ULILB011.pdf#page=72>) — With the stipulated leader and challenger properties, fixed target allocation or IDS with randomization or tracking gives the same finite-mean sufficient-exploration property.
- **Bandyopadhyay et al. · Dec 2024** · [Proposition 3.1 and Theorem 3.1, p. 6, and Appendix J.4, p. 75, p. 6](<https://proceedings.neurips.cc/paper_files/paper/2024/file/7aebeabf3c031ab5395db836e0b73473-Paper-Conference.pdf#page=6>) — AT2 and IAT2 attain the exact asymptotic fixed-confidence sample complexity using BOLD-type balancing and separate polynomial forced exploration. The appendix reports adequate exploration in experiments with distinct means and possible failure of unforced AT2 when inferior means tie. These experiments leave the finite expected transient unproved.

The question fixes the empirical-best leader, transportation-cost challenger and exact BOLD balancing rule for distinct Gaussian means, with no extra scheduled pulls after initialization.

## Source

Marc Jourdan · [Solving Pure Exploration Problems with the Top Two Approach](<https://pepite-depot.univ-lille.fr/LIBRE/EDMADIS/2024/2024ULILB011.pdf#page=70>) · PhD thesis, Université de Lille · Section 2.3.3, immediately after Lemma 2.12 (printed p. 58); Equation (2.22), PDF p. 69, p. 70.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-347) · [All questions](../../../README.md)
