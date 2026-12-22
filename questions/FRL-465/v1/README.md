# Does one belief threshold always suffice for noisy route exploration?

FRL-465 · Revision 1 · Conjecture · Posed 3 Dec 2018 · [FrontierRL](https://frontierrltheory.com/questions/frl-465.html)

Partial observability › Controlled belief dynamics · Two-route POMDP · Policy structure

A traveler can take a safe route or try a changing route whose costs also reveal information about its hidden condition. Is the optimal trade-off completely described by one threshold in the probability that the uncertain route is bad?

## Formulation

A known two-state Markov chain S_t∈{H,L} stays in its current state with probability q∈[1/2,1), independently of the chosen route. At each step the controller chooses P1 or P2 from past actions and observations. P1 yields a binary hazard Y with Pr(Y=1|H)=p and Pr(Y=1|L)=1−p, for p∈(1/2,1], and incurs the observed cost cY for c strictly positive. Hazard draws are conditionally independent given the hidden states. P2 costs a known m and gives no observation. Take m strictly between (1−p)c and pc. Costs and observations precede state transitions. For every initial belief x=Pr(S_1=H), minimize the infinite-horizon expected discounted cost over all history-based policies, with fixed discount β∈(0,1). Let Q(x,a) be the optimal cost conditional on first taking route a, and D(x)=Q(x,P1)−Q(x,P2).

$$
\exists x_*\in[0,1]:\quad D(x)\le0\ (x<x_*),\quad D(x_*)=0,\quad D(x)\ge0\ (x>x_*)
$$

For every admissible parameter choice, must there exist a single belief threshold x_* such that the uncertain route is optimal below it, the fixed-cost route is optimal above it, and either is optimal at it? The inequalities allow action ties elsewhere. Restricting the problem to strict immediate-cost crossing is an editorial convention consistent with the authors’ motivating comparison.

## What the evidence establishes

- **Meshram et al. · 19 Dec 2017** · [Theorem 2 and Conjecture 1 (pp. 5–6), p. 5](<https://arxiv.org/pdf/1603.04739v3#page=5>) — An earlier single-threshold conjecture concerns a broader class of noisy hidden-state bandits with possible action-dependent transitions. Exact threshold optimality is proved there under specified small transition-probability differences.
- **Li et al. · 3 Dec 2018** · [Proposition 4 and Corollary 5 on p. 5; Proposition 7 on p. 6, p. 5](<https://arxiv.org/pdf/1812.00574v1#page=5>) — The authors establish threshold optimality whenever β(2q−1) is strictly below 2/3. They also prove that exploring is optimal wherever its immediate expected cost is no greater than the fixed route's cost.
- **Liu et al. · 25 Aug 2026** · [Theorems 1 and 2, p. 7](<https://arxiv.org/pdf/2501.00236v3#page=7>) — For noisy multilevel observations and a passive subsidy, threshold optimality is proved under explicit discount, transition and observation-separation restrictions. The unrestricted noisy-signal case is outside the theorem.
- **Li · 3 Sept 2026** · [Theorem 1.1, model Eq. (2.6) on p. 4 and Proposition 3.2 on p. 8, p. 3](<https://arxiv.org/pdf/2608.09368v2#page=3>) — A 2026 preprint by Yunpeng Li reports a threshold theorem for a related two-site moving-target search problem. Search ends at detection, and the only continuing outcome is an unsuccessful search. The route problem keeps running after either hazard outcome.

Action-dependent hidden transitions, termination after a hazard report, or multiple uncertain routes change the model.

## Source

Yunpeng Li, Costas Courcoubetis, Lingjie Duan · [Recommending Paths: Follow or Not Follow?](<https://arxiv.org/pdf/1812.00574v1#page=5>) · arXiv 1812.00574v1 · Section III, Conjecture 3, under Assumption 1, p. 5.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-465) · [All questions](../../../README.md)
