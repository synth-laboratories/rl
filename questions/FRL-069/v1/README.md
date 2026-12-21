# How much do repeated demonstrations reveal about hidden rewards?

FRL-069 · Revision 1 · Open question · Posed Jul 2024 · [FrontierRL](https://frontierrltheory.com/questions/frl-069.html)

Imitation learning › Inverse bandit learning · Action-only demonstrations · Reward error and regret

A learner explores before it settles on a good choice. If we can watch that process start over several times, how much can we learn about the rewards while keeping the cost of each run low?

## Formulation

Consider a K-arm bandit with independent reward draws in [0,1], T ≥ K ≥ 2, and one best arm. The observer knows its mean μ⋆ but does not know its index. It sees only the arm sequences from n independent fresh runs of length T on the same bandit. The demonstrator uses Guo et al.’s Algorithm 2 with known α strictly between zero and one. Unpulled arms have infinite confidence width. For a pulled arm its index adds sqrt(2(T^α−1)/(α times its pull count)) to its sample mean. Use a fixed known tie rule. Per-run expected regret is the expected sum of the gaps μ⋆−μᵢ for the arms pulled.

$$
E_i(n,T,r,\alpha)=\inf_{\widehat\mu}\sup_{\nu\in\mathcal B_i(T,r,\alpha)}\mathbb E_\nu|\widehat\mu_i-\mu_i|
$$

What matching upper and lower bounds describe this error as the restart count and per-run regret budget r vary? The class Bᵢ contains the stipulated bandit laws where arm i is suboptimal and the demonstrator’s per-run expected regret is at most r. Allow prescribed ranges of gaps in rate comparisons. The estimator returns all arm means from action logs. The risk measures one suboptimal arm at a time. Bounded rewards, this minimax risk and equal-length independent restarts specify the editorial benchmark. Total expected regret is at most nr.

## What the evidence establishes

- **Petriconi & Vernade · Jul 2024** · [Section 4.2, Figure 2, p. 4](<https://petriconi.org/assets/pdf/ARLET_2024.pdf#page=4>) — A two-arm simulation compares one and fifty demonstrations under squared error. Aggregating the runs improves the reward estimates in this example.
- **Guo et al. · Mar 2022** · [Corollary 4.3 and Theorem 4.2 on p. 7, p. 8](<https://proceedings.mlr.press/v151/guo22b/guo22b.pdf#page=8>) — For one run and two arms, the informal corollary gives an inverse-root regret rate up to logarithms and gap factors, with a constant cap on the lower bound. The formal upper bound requires a sufficiently long run relative to the arm gaps.
- **Petriconi et al. · 19 Oct 2026** · [Theorem 4.2, p. 6](<https://arxiv.org/pdf/2610.26103v1#page=6>) — For a known batched probability-matching policy, actions from a single run estimate the learner’s internal posterior reward gaps. Each batch repeats one action distribution.
- **Ma et al. · 3 Dec 2026** · [Section 2.3, Theorem 1, p. 9](<https://arxiv.org/pdf/2612.06557v1#page=9>) — Above a local regret threshold, the square root of regret times the expected length of a valid reward confidence interval has a positive lower bound. The Gaussian bandit data include observed rewards.

Independent runs reset the learner’s information, so they change the observation law even at the same total number of actions.

## Source

Michela Petriconi, Claire Vernade · [Open Problem: Reward Estimation in Inverse Bandit Problems](<https://petriconi.org/assets/pdf/ARLET_2024.pdf#page=4>) · ICML ARLET 2024 · Section 4.2, Question 3, p. 4.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-069) · [All questions](../../../README.md)
