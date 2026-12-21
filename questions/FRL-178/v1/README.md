# Does the cost of learning rewards grow quadratically with the state count?

FRL-178 · Revision 1 · Open question · Posed 10 Feb 2024 · [FrontierRL](https://frontierrltheory.com/questions/frl-178.html)

Imitation learning › Inverse reinforcement learning · Offline tabular MDP · Logged episodes

Offline inverse reinforcement learning can estimate a family of rewards that explain an expert’s decisions. The known sample bounds leave open whether the required number of episodes grows quadratically with the number of states when the action set is small.

## Formulation

Consider a tabular MDP with S states, A actions, horizon H, a fixed start and unknown stage-dependent transitions Pₕ. Each of K independent episodes under a behavior policy b records the visited states, the actions taken and the deterministic expert’s action eₕ(s) at each visited state. Rewards are hidden. For a fixed evaluation policy π, the sum over times, states and actions of the visitation probability under π divided by that under b is at most HSC★. Use 0/0=0 and treat positive mass divided by zero as infinite. For every V and B with |Vₕ(s)|≤H−h+1, V at H+1 zero, and Bₕ(s,a) between zero and H−h+1, the target reward at (h,s,a) is Vₕ(s) minus the expected next value under Pₕ, minus Bₕ(s,a) if a differs from eₕ(s).

$$
K_{\min}(H,S,A,C^\star,\varepsilon)\gtrsim H^2 C^\star S^2/\varepsilon^2
$$

Kₘᵢₙ is the least budget guaranteeing error at most ε with probability at least 2/3 on every admissible instance. For each V, B and stage, compare expected remaining returns under the estimated and target rewards from the same state, both under π and the true dynamics. Average the absolute difference over that stage’s state law under π. Take the supremum over the parameters and stages. Can S replace min(S,A) in the lower bound, even with fixed A? Use H,S≥4, A≥2, C★≥2 and positive ε at most (H−2)/1024.

## What the evidence establishes

- **Zhao et al. · Jul 2024** · [Theorems 8 and 10, p. 7](<https://raw.githubusercontent.com/mlresearch/v235/main/assets/zhao24m/zhao24m.pdf#page=7>) — For the full parameter box, the lower bound scales as H²SC★ min(S,A)/ε². For small errors, the upper bound has quadratic state dependence and quartic horizon dependence up to logarithms. The estimator also satisfies a pointwise pessimism guarantee.
- **Metelli et al. · Jul 2023** · [Theorem 5.1, p. 6](<https://proceedings.mlr.press/v202/metelli23a/metelli23a.pdf#page=6>) — Quadratic state dependence is necessary for estimating a feasible reward set with a Hausdorff loss and direct simulator access.
- **Lazzati et al. · Jul 2024** · [Theorem 5.1 and Definition 4.3 on p. 6, p. 7](<https://raw.githubusercontent.com/mlresearch/v235/main/assets/lazzati24a/lazzati24a.pdf#page=7>) — With separate behavior and expert logs, IRLO estimates inner and outer feasible reward sets defined using the transition kernels compatible with the logged support. Its loss compares sets under a Hausdorff distance.
- **Lazzati et al. · Nov 2026** · [Theorem 7 and Definition 12 on p. 30, p. 33](<https://www.jmlr.org/papers/volume27/25-0105/25-0105.pdf#page=33>) — Using separate expert and behavior logs, CATY-OFF-IRL estimates best and worst compatibility scores uniformly over a supplied candidate class. Its rate depends on the smallest positive behavior occupancy.

Estimating an unindexed set of feasible rewards or testing the compatibility of supplied rewards would change the required output.

## Source

Lei Zhao, Mengdi Wang, Yu Bai · [Is Inverse Reinforcement Learning Harder than Standard Reinforcement Learning? A Theoretical Perspective](<https://raw.githubusercontent.com/mlresearch/v235/main/assets/zhao24m/zhao24m.pdf#page=7>) · ICML 2024 · Section 4.4, paragraph after Theorem 10, and Theorem H.2 on p. 50, p. 7.

[Original formulation · arXiv v2, p. 10](<https://arxiv.org/pdf/2312.00054v2#page=10>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-178) · [All questions](../../../README.md)
