# How much does a longer episode cost when the dynamics are smooth?

FRL-078 · Revision 1 · Open question · Posed 25 Oct 2026 · [FrontierRL](https://frontierrltheory.com/questions/frl-078.html)

Learning theory › Smooth online reinforcement learning · Continuous episodic MDP · Minimax expected regret

Smoothness lets an agent learn about nearby states and actions from a single visit. The sharp rate is known when episodes have fixed length. How does that rate change when the horizon grows along with the number of episodes?

## Formulation

Use an episodic MDP with H ≥ 2 steps, T ≥ 2 episodes and unit cubes of fixed positive dimensions dS and dA for states and actions. The learner knows H, T, the normalized Sobolev kernel of smoothness ν and norm bounds Br and Bp. It observes states and rewards in [0,1] as it acts. At each stage the mean reward has RKHS norm at most Br. At stages before the last, each Lebesgue transition density section as a function of the current state and action has RKHS norm at most Bp. Fix Br positive and Bp above the norm of the constant-one function. Before each episode an adversary chooses the observed start using earlier trajectories and private randomness. Regret sums gaps to the optimal expected total reward from each start.

$$
\mathfrak R(T,H)=\inf_{\mathrm{Alg}}\sup_{M,\mathrm{Adv}}\mathbb E[\mathrm{Reg}(T)]
$$

Determine the minimax expected cumulative regret up to logarithmic factors in T and H, and give a learner that attains it. Fix the dimensions, smoothness, kernel and norm bounds. Require comparison constants uniform in T and H. This is the horizon and episode part of the authors’ joint question, with unrestricted computation.

## What the evidence establishes

- **Hu & Simchi-Levi · 7 Nov 2026** · [Theorem 7.1 and equation (7.3), p. 28](<https://arxiv.org/pdf/2610.34045v2#page=28>) — For fixed kernel and norm parameters, the upper bound scales as H³ times T to the larger of eA and eB, up to logs. Here eA = (ν + dA)/(2ν + dA) and eB = (ν + dA + 3dS/2)/(2ν + dA + 2dS).
- **Hu & Simchi-Levi · 7 Nov 2026** · [Theorem 7.2 and equation (7.4), p. 30](<https://arxiv.org/pdf/2610.34045v2#page=30>) — The lower bound is the larger of cA times T to the power eA and cB times floor(H/2) times T to the power eB. The positive constants cA and cB are independent of H and T. The episode exponent therefore matches for fixed H.
- **Maran et al. · Dec 2024** · [Section 4, Theorem 4, p. 8](<https://proceedings.neurips.cc/paper_files/paper/2024/file/8ac80f6cdd1fffc43a4ba4ba49f40186-Paper-Conference.pdf#page=8>) — A separate locally linear method obtains sublinear episode regret and polynomial horizon dependence for mildly smooth Bellman operators. Its episode power and smoothness model differ from the Sobolev minimax comparison.

Fixing H before letting T grow, replacing trajectories with simulator queries, or bounding total reward per episode by one changes the rate comparison.

## Source

Haichen Hu, David Simchi-Levi · [Minimax Regret for Sobolev Kernel-Based Reinforcement Learning](<https://arxiv.org/pdf/2610.34045v2#page=31>) · arXiv 2610.34045v2 · Section 8, joint minimax dependence, p. 31.

[Sobolev formulation · October 2026 preprint, p. 28](<https://arxiv.org/pdf/2610.34045v1#page=28>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-078) · [All questions](../../../README.md)
