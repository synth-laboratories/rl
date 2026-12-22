# Can a continuous-action bandit pay for reward corruption additively?

FRL-370 · Revision 1 · Open question · Posed 29 May 2023 · [FrontierRL](https://frontierrltheory.com/questions/frl-370.html)

Exploration › Robust metric bandits · Weak reward corruption · Cumulative regret

When an adversary can distort rewards before seeing the learner's next action, can the extra regret from distortion be bounded separately from the ordinary cost of exploring a continuous landscape?

## Formulation

Actions lie in a known compact metric space (X,D) of diameter at most one and finite covering dimension. The unknown mean reward μ is 1-Lipschitz. Before each action, each arm has an independently drawn reward with centered 1-sub-Gaussian noise under its fixed law. Each round a weak adversary knows μ, all current uncorrupted arm rewards and past actions, then chooses a corruption function c_t before the learner draws its next action. The learner observes μ(x_t)+η_t+c_t(x_t). Each |c_t(x)|≤1, and Σ_t sup_x |c_t(x)|≤C for an unknown C∈[0,T]. Let R_T be the sum of true mean reward gaps. Let z be an exponent for which the r-optimal set can be covered by at most K_z r^(−z) balls of radius r/16, for all r∈(0,1] and some finite K_z. The learner does not know z or K_z.

$$
R_T=\widetilde O\left(T^{(z+1)/(z+2)}+G(C)\right)\quad\text{with probability }1-\delta
$$

Does one algorithm, given T and δ in (0,1) but neither C nor z, achieve this for every allowed reward function, every exponent z satisfying the covering bound and every weak adversary? The function G is finite and nonnegative, depends on C and possibly the metric and covering constants, and is independent of T. Logarithmic factors may depend on T and 1/δ. Nonlogarithmic constants can depend on the covering parameters but are uniform in T, C and δ. This covering formulation accommodates spaces where a smallest exponent need not exist. The authors ask for additive separation without specifying a power of C. The high-probability formulation follows their upper bound.

## What the evidence establishes

- **Kang et al. · Dec 2023** · [Theorem 5.1, p. 7](<https://proceedings.neurips.cc/paper_files/paper/2023/file/238f3b98bbe998b4f2234443907fe663-Paper-Conference.pdf#page=7>) — The proposed RMEL policy achieves high-probability regret of order (1+C^{1/(z+2)})T^{(z+1)/(z+2)} up to logarithmic factors, without knowing C or z.
- **Kang et al. · Dec 2023** · [Theorem 5.2, p. 7](<https://proceedings.neurips.cc/paper_files/paper/2023/file/238f3b98bbe998b4f2234443907fe663-Paper-Conference.pdf#page=7>) — Even with C supplied, some Lipschitz instances force regret of order C with probability at least one half under a weak adversary.
- **Gupta et al. · Jun 2019** · [Theorem 1, p. 5](<https://proceedings.mlr.press/v99/gupta19a/gupta19a.pdf#page=5>) — For a fixed finite set of bounded-reward arms, BARBAR attains high-probability regret with an additive KC corruption term and the ordinary gap-dependent exploration term.
- **Hu & Chen · Dec 2025** · [Theorem 1, p. 5](<https://papers.neurips.cc/paper_files/paper/2025/file/5c2f09eb5e417f5c08f702f67d7f5907-Paper-Conference.pdf#page=5>) — For bounded-reward finite-arm bandits, BARBAT removes K from the corruption term in expected regret. Its remaining exploration terms depend on the individual gaps and the minimum positive gap.

An adversary that observes x_t before choosing its corruption is stronger and admits a different lower bound with the horizon and corruption budget coupled.

## Source

Yue Kang, Cho-Jui Hsieh, Thomas C. M. Lee · [Robust Lipschitz Bandits to Adversarial Corruptions](<https://proceedings.neurips.cc/paper_files/paper/2023/file/238f3b98bbe998b4f2234443907fe663-Paper-Conference.pdf#page=7>) · NeurIPS 2023 · Section 5.1, discussion between Theorems 5.1 and 5.2, p. 7.

[Original formulation · May 2023 preprint, p. 8](<https://arxiv.org/pdf/2305.18543v1#page=8>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-370) · [All questions](../../../README.md)
