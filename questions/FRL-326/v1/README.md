# Can a classification oracle exploit small losses in contextual bandits?

FRL-326 · Revision 1 · Open question · Posed Jul 2017 · [FrontierRL](https://frontierrltheory.com/questions/frl-326.html)

Learning theory › Oracle efficient learning · Stochastic contextual bandits · First-order regret

When a good decision policy almost always avoids losses, statistical learning can be much faster. Can an efficient contextual bandit learner exploit that property using an ordinary policy optimization oracle?

## Formulation

Let X be a context space, [K] a set of actions and Π a finite class of N policies from X to [K]. Each of T rounds draws (x_t, ℓ_t) independently from the same unknown distribution, with ℓ_t in [0,1]^K. The learner sees x_t, chooses a_t and sees only ℓ_t(a_t). Define π* to minimize expected loss over Π, L* = T E[ℓ(π*(x))] and R_T = Σ_t(ℓ_t(a_t) − ℓ_t(π*(x_t))). Supply L* in advance, as in the original question, and let δ∈(0,1) be the confidence parameter. An oracle returns a policy minimizing total loss on any supplied context and loss-vector dataset. The runtime, including oracle calls but excluding time spent inside the oracle, must be polynomial in T, K and log N. The learner is given no realizable loss-prediction class.

$$
R_T=\widetilde O((L_\star^{2/3}+1)\operatorname{poly}(K,\log(N/\delta)))
$$

Can one algorithm guarantee this bound with probability at least 1 minus δ for every joint data distribution and finite policy class, subject to the specified oracle-efficiency condition? The tilde follows the source and hides logarithms in T, K and log(N/δ).

## What the evidence establishes

- **Agarwal et al. · Jun 2014** · [Theorem 1, p. 2](<https://proceedings.mlr.press/v32/agarwalb14.pdf#page=2>) — A classification oracle already suffices for statistically optimal stochastic contextual-bandit regret measured in the total number of rounds.
- **Allen-Zhu et al. · Jul 2018** · [Theorem 1.1, p. 1](<https://proceedings.mlr.press/v80/allen-zhu18b/allen-zhu18b.pdf#page=1>) — MYGA obtains a square-root small-loss expected regret bound with an explicit expert class. Its algorithm maintains policy weights and does not give the requested oracle efficiency.
- **Foster & Krishnamurthy · Dec 2021** · [Theorem 1, and oracle model discussion on page 2, p. 4](<https://proceedings.neurips.cc/paper/2021/file/9d684c589d67031a627ad33d59db65e5-Paper.pdf#page=4>) — FastCB obtains first-order regret under realizability using online log-loss regression. The authors explicitly identify the remaining difference from Problem (Q2), which supplies only a policy optimization oracle.

Supplying a well-specified loss-prediction class and an online logarithmic-loss regression oracle changes the information and computational resources available to the learner.

## Source

Alekh Agarwal, Akshay Krishnamurthy, John Langford, Haipeng Luo, Robert E. Schapire · [Open Problem: First-Order Regret Bounds for Contextual Bandits](<https://proceedings.mlr.press/v65/agarwal17a/agarwal17a.pdf#page=2>) · COLT 2017 · PMLR 65 · Section 2, Problem (Q2) and footnote 2, p. 2.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-326) · [All questions](../../../README.md)
