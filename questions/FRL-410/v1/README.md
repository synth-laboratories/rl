# How many mistakes are unavoidable with fallible experts and correctness-only feedback?

FRL-410 · Revision 1 · Open question · Posed 12 Feb 2024 · [FrontierRL](https://frontierrltheory.com/questions/frl-410.html)

Learning theory › Bandit expert advice · Fallible experts · Total mistakes

A predictor sees several experts guess a label and learns only whether its own guess was correct. How many mistakes can a committed adversary force when the best expert has a bounded number of errors?

## Formulation

Fix n≥k≥2 experts and labels, respectively, and an integer mistake budget r≥0. Before play, an oblivious adversary fixes an arbitrary finite sequence of expert prediction vectors in [k]^n and true labels in [k]. At least one fixed expert is wrong at most r times. Each round the learner sees all the current expert predictions, picks a label using its history and private randomness, and observes only a bit indicating whether its prediction was correct. It knows n, k and r, but no bound on the number of rounds. Let M(n,k,r) be the infimum over randomized learners of the supremum over all these finite input sequences of their expected total number of mistakes.

$$
\Omega(k\log_k n+r)\le M(n,k,r)\le O(k\log_k n+kr)
$$

What is the tight asymptotic order of M jointly in n, k and r, with universal constants? For r=O(log base k of n) both known bounds have the same order. The unresolved regime includes larger mistake budgets and variable k. The r-aware minimax convention follows Section C. Their existing upper bound extends to unknown r up to a constant factor.

## What the evidence establishes

- **Filmus et al. · Dec 2024** · [Theorem C.12, p. 23](<https://proceedings.neurips.cc/paper_files/paper/2024/file/ea2f5244b30cefefa66f1813693ca2dc-Paper-Conference.pdf#page=23>) — The authors prove a sharp bound of order k(log base k of n + r) when an adaptive adversary is permitted to satisfy the mistake budget only relative to the observed feedback. In the oblivious case, they match the bounds for small r.
- **Filmus et al. · Dec 2024** · [Proposition E.2 and discussion on pp. 23, 26, p. 25](<https://proceedings.neurips.cc/paper_files/paper/2024/file/ea2f5244b30cefefa66f1813693ca2dc-Paper-Conference.pdf#page=25>) — The authors report a tight bound of order k+r in the special case of k experts and k labels for every r. Proposition E.2 directly establishes it for the constant-function class.
- **Erez et al. · Jun 2024** · [Corollary 2, p. 9](<https://proceedings.mlr.press/v247/erez24a/erez24a.pdf#page=9>) — For finite hypothesis classes, a more general horizon-dependent regret guarantee exploits the single correct label per example and improves the dependence on the number of labels in some parameter regimes.
- **Allen-Zhu et al. · Jul 2018** · [Theorem 1.1, p. 1](<https://proceedings.mlr.press/v80/allen-zhu18b/allen-zhu18b.pdf#page=1>) — For general contextual bandits with n experts and k arms, MYGA gives an expected first-order regret bound controlled by the square root of k times the best expert loss and a logarithmic factor, with an additive term k log(n+T). Its dependence on the horizon T prevents it from establishing the required horizon-uniform rate.

Feedback revealing the true label after an error, or an adaptive adversary allowed to satisfy weak realizability, changes the decision problem.

## Source

Yuval Filmus, Steve Hanneke, Idan Mehalel, Shay Moran · [Bandit-Feedback Online Multiclass Classification: Variants and Tradeoffs](<https://proceedings.neurips.cc/paper_files/paper/2024/file/ea2f5244b30cefefa66f1813693ca2dc-Paper-Conference.pdf#page=6>) · NeurIPS 2024 · Section 1.2, after Theorem 1.6 (see also Section 4.1, p. 10), p. 6.

[Original formulation · 2024 preprint, p. 7](<https://arxiv.org/pdf/2402.07453v1#page=7>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-410) · [All questions](../../../README.md)
