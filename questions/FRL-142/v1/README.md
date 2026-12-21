# Can an efficient learner save samples by comparing policies?

FRL-142 · Revision 1 · Open question · Posed 11 Jun 2024 · [FrontierRL](https://frontierrltheory.com/questions/frl-142.html)

Exploration › Policy identification · Tabular episodic MDPs · Episodes and computation

Two policies may disagree only in states they rarely visit. A learner can save episodes by estimating those differences, but the known procedure can spend exponential time comparing candidate policies.

## Formulation

Use a finite tabular MDP with S states, A actions, horizon H, a fixed known initial state, and unknown stage-dependent transitions and reward laws on [0,1]. The learner collects full episodes online and can select a new exploration policy each episode. Let Π contain all deterministic Markov policies, specified implicitly by the state and action sets and the horizon. Given ε,δ∈(0,1), the learner must stop and return a policy within ε of the best policy in Π, measured from the initial state. Let B_PERP(M,ε,δ) be the episode bound in Theorem 1 at failure parameter δ/2.

$$
\Pr_M\!\left(V^*-V^{\widehat\pi}\le\varepsilon,\ \tau\le\widetilde O(B_{\rm PERP})\right)\ge1-\delta
$$

Can one learner satisfy this for every such M, with total computation polynomial in S, A, H, the episodes used, 1/ε and log(1/δ)? The benchmark includes the design cost for differences in occupancies, the cost of one reference policy and the full lower-order polynomial term. Any extra logarithms may depend only on S, A, H, 1/ε and 1/δ, with universal constants. The implicit deterministic class and the requirement to preserve the full bound specify an editorial version of the authors’ oracle question.

## What the evidence establishes

- **Narang et al. · Dec 2024** · [Theorem 1 and Lemma 2, p. 6](<https://proceedings.neurips.cc/paper_files/paper/2024/file/28795419a644f41ede3fa058b13fc622-Paper-Conference.pdf#page=6>) — PERP attains the bound by estimating policy differences and running a reference policy. The advantages in episode count shown in Lemma 2 use a restricted policy class. The algorithm operates on an explicit policy list.
- **Al-Marjani et al. · Jul 2023** · [Section 4.2, Theorem 7, p. 12](<https://proceedings.mlr.press/v195/al-marjani23a/al-marjani23a.pdf#page=12>) — PRINCIPLE eliminates policies implicitly using occupancy constraints and attains a policy-gap-dependent episode bound in polynomial time. Its proportional-coverage benchmark uses individual policy occupancies.
- **Al-Marjani et al. · 31 Oct 2023** · [Theorem 1, with comparison in Section 4, p. 4](<https://arxiv.org/pdf/2311.05638v1#page=4>) — For unit-variance Gaussian rewards, an asymptotic episode lower bound depends on differences in policy occupancies under alternative reward models with the same transitions. Such alternatives leave out uncertainty in the transition law.
- **Kone & Jamieson · 5 May 2026** · [Theorem 4 and Lemma 5, with Appendix L, pp. 66–68, p. 7](<https://arxiv.org/pdf/2605.03921v1#page=7>) — PIPS attains an instance-dependent asymptotic sample coefficient for exact identification with Gaussian rewards. Its proposed positive ε extension leaves computational tractability open.

An explicit small policy list permits enumeration, and a simulator that starts at arbitrary states removes an exploration constraint.

## Source

Adhyyan Narang, Andrew Wagenmaker, Lillian J. Ratliff, Kevin Jamieson · [Sample Complexity Reduction via Policy Difference Estimation in Tabular Reinforcement Learning](<https://proceedings.neurips.cc/paper_files/paper/2024/file/28795419a644f41ede3fa058b13fc622-Paper-Conference.pdf#page=10>) · NeurIPS 2024 · Section 7, limitations paragraph on avoiding policy enumeration, p. 10.

[Original oracle question · arXiv 2406.06856v1, p. 12](<https://arxiv.org/pdf/2406.06856v1#page=12>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-142) · [All questions](../../../README.md)
