# Can a learner train both levels of an option hierarchy without a coverage penalty?

FRL-122 · Revision 1 · Open question · Posed 15 Sept 2023 · [FrontierRL](https://frontierrltheory.com/questions/frl-122.html)

Learning theory › Hierarchical reinforcement learning · Online option learning · Cumulative regret

Learning which option to use changes which situations each option sees during training. Drappo, Metelli and Restelli ask whether the resulting visitation-ratio factors are necessary in their regret guarantee.

## Formulation

Use K online episodes from a fixed start in a fully observed MDP with S states, A primitive actions, horizon H, known bounded primitive rewards and unknown stage-dependent transitions. The learner receives O admissible options with given start sets and termination rules, local state and action sets and local rewards. It observes primitive transitions and rewards while executing options. Each option's internal policy must be learned, and H_O is the largest option duration cap. Under Assumption 4.1, for every optimal selector, every locally optimal internal policy for an option it uses is also optimal for that option in the joint problem. Compare to the best jointly chosen selector and internal policies.

$$
R_K \le \widetilde O\!\left(H\sqrt{SOKd}+H_O\sqrt{OSAKH_O}\right)+B
$$

Can an online learner guarantee this regret with probability at least 1−δ uniformly over the stated model class and independently of visitation ratios? Here d is the average number of options invoked across the learner's K episodes. R_K sums expected value gaps to the joint optimum. The display permits a K-independent additive cost B polynomial in the structural parameters and log(1/δ). Both this convention and allowing any algorithm specify one reading of the authors' question.

## What the evidence establishes

- **Drappo et al. · Aug 2024** · [Lemma 4.2 and Theorem 4.3, p. 8](<https://rlj.cs.umass.edu/2024/papers/RLJ_RLC_2024_110.pdf#page=8>) — The two leading terms for alternating learning each have a multiplicative factor from the change in state-and-stage visitation between policies at the other level.
- **Drappo et al. · May 2025** · [Theorem 4.1, p. 7](<https://raw.githubusercontent.com/mlresearch/v258/main/assets/drappo25a/drappo25a.pdf#page=7>) — For a specified sparse-reward hierarchy, a regret bound uses low-level learning costs and failure probabilities of optimal subtasks. It relies on the known high-level structure and an optimistic low-level learner.
- **Drappo et al. · Aug 2024** · [Theorem 3.1, p. 5](<https://rlj.cs.umass.edu/2024/papers/RLJ_RLC_2024_110.pdf#page=5>) — For fixed trained options and known option rewards, Options-UCBVI attains the high-level leading term with no learned low-level policies to account for.
- **Jonsson et al. · 31 Jul 2026** · [Theorems 4.1–4.2, p. 7](<https://arxiv.org/pdf/2607.29294v1#page=7>) — Under an assumption tying local policy suboptimality to exit laws and rewards, HBPI-UCRL learns both levels with a finite fixed-confidence episode budget. The guarantee evaluates the final policy.

Fixing all option policies before training or replacing Assumption 4.1 by a specified sparse-goal decomposition changes the learning problem.

## Source

Gianluca Drappo, Alberto Maria Metelli, Marcello Restelli · [A Provably Efficient Option-Based Algorithm for both High-Level and Low-Level Learning](<https://rlj.cs.umass.edu/2024/papers/RLJ_RLC_2024_110.pdf#page=9>) · RLJ / RLC 2024 · Section 5, Conclusions, p. 9.

[Original formulation · EWRL 2023, p. 10](<https://re.public.polimi.it/retrieve/7e718ec0-c81b-41e9-815a-13afb65b525a/TwoPhase_EWRL2023_cameraready.pdf#page=10>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-122) · [All questions](../../../README.md)
