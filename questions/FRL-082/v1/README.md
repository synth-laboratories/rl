# Can an offline learner use trajectories from a mix of policies?

FRL-082 · Revision 1 · Open question · Posed 27 May 2024 · [FrontierRL](https://frontierrltheory.com/questions/frl-082.html)

Learning theory › Offline data access · Unlabeled trajectory mixture · Episodes for policy learning

A stored dataset may combine runs from several controllers. Can their combined coverage support learning when the log omits which controller generated each run?

## Formulation

Use a finite layered H-stage MDP with fixed start, finite actions and rewards in [0,1]. Every Markov policy has exactly linear action values in d features of norm at most one, with coefficient norms bounded by B. Each independent episode starts by drawing a logger from an unknown mixture of at most m Markov policies and follows it to the end. Record all states, actions and rewards through the terminal state, with access to features for all actions at logged and deployment states. The mixture labels and component action probabilities are hidden. If μₕ is the logged state-action law and dₕ(π) is the law for policy π, a supplied C satisfies dₕ(π) ≤ Cμₕ pointwise for every stage and Markov policy. The coverage bound applies to the combined law.

$$
n=\operatorname{poly}(H,d,m,|A|,C,1/\varepsilon,\log(2+B),\log(1/\delta))
$$

Can a learner use at most this many trajectories to return a policy within ε of optimal expected total reward with probability at least 1−δ, uniformly over the number of states? Computation is unrestricted. The finite-state exact-realizability case and the unlabeled one-time choice of logger per episode specify the mixture extension for this question.

## What the evidence establishes

- **Tkachuk et al. · Jun 2026** · [Theorem 2, p. 5](<https://raw.githubusercontent.com/mlresearch/v336/main/assets/tkachuk26a/tkachuk26a.pdf#page=5>) — A tighter analysis gives Õ(C³H⁷d³/ε²) full trajectories for policy optimization with one unknown Markov logger and all-policy coverage.
- **Zheng · 8 Nov 2026** · [Assumption 2.2 and Theorem 2.4, p. 3](<https://arxiv.org/pdf/2611.11423v1#page=3>) — A later preprint gives a method using polynomially many arithmetic operations under exact all-policy realizability, all-policy coverage and complete trajectories from one unknown Markov logger.
- **Foster et al. · 30 Aug 2022** · [Theorem 1.2, continued on p. 5, p. 4](<https://arxiv.org/pdf/2111.10919v2#page=4>) — A lower bound allows a logging distribution formed from a policy mixture in a discounted model. The observations are independent one-step transitions.

Resampling a logger independently at each decision changes the distribution of full trajectories.

## Source

Volodymyr Tkachuk, Gellért Weisz, Csaba Szepesvári · [Trajectory Data Suffices for Statistically Efficient Learning in Offline RL with Linear q^π-Realizability and Concentrability](<https://proceedings.neurips.cc/paper_files/paper/2024/file/97aa3f6600add4b521e1f2ae297653ad-Paper-Conference.pdf#page=10>) · NeurIPS 2024 · Section 6, limitations on the data collection policy, p. 10.

[Original formulation · 27 May 2024 preprint, p. 10](<https://arxiv.org/pdf/2405.16809v1#page=10>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-082) · [All questions](../../../README.md)
