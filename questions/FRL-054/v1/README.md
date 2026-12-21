# Is choosing the best scores beyond a planning window NP-hard?

FRL-054 · Revision 1 · Conjecture · Posed 15 Jan 2026 · [FrontierRL](https://frontierrltheory.com/questions/frl-054.html)

Planning › Model predictive control · Rolling lookahead · Computational complexity

A planner can see the next few moves exactly. It scores the state just beyond that window, takes one action and plans again. Is finding the best table of these scores computationally hard even when the environment is known?

## Formulation

Use a finite tabular process with a fixed initial state and rewards in [0,1]. At each step the planner observes the realized rewards and successors for every reachable plan in its window. It maximizes their sum plus a score that depends only on the ending state and time. It executes just the first move. The window then advances one step, keeping the outcomes that overlap. Terminal scores after the episode are zero.

$$
\exists\,W:\quad \mathbb E_{\pi_W}\!\left[\sum_{h=1}^{H}R_h\right]\ge b
$$

Merlis conjectures that global optimization of the scores is NP-hard. We use this decision version. Given a window length, model and rational threshold b, is it NP-hard to decide whether some real score table W fixed before play achieves the target? The objective counts actual rewards. The scores only guide the planner.

## What the evidence establishes

- **Merlis · 25 Oct 2026** · [Section 2, lookahead information, p. 3](<https://arxiv.org/pdf/2601.10418v2#page=3>) — Time steps are independent. Within a step the outcomes of alternative moves can be correlated.
- **Merlis · 25 Oct 2026** · [Appendix I.2, equation 37, p. 40](<https://arxiv.org/pdf/2601.10418v2#page=40>) — The controller chooses a plan using a terminal score, then renews its preview after each action.
- **Merlis · 25 Oct 2026** · [Claim I.1, p. 41](<https://arxiv.org/pdf/2601.10418v2#page=41>) — A local way of assigning scores can lose an exponential factor. A globally chosen table succeeds in the same examples.
- **Pla et al. · 25 Oct 2026** · [Theorem 2, p. 7](<https://arxiv.org/pdf/2510.19372v3#page=7>) — Exact planning with rolling transition previews is hard in the discounted model. That theorem allows the controller to use the whole observation in its policy.
- **Pla et al. · 28 Sept 2026** · [Theorem 1 and Theorem 2 on p. 6, p. 4](<https://arxiv.org/pdf/2609.11807v2#page=4>) — Fixed discounts also admit a hardness result, alongside a randomized approximation algorithm at fixed depth. The policies need not arise from a table of continuation scores.
- **Lu et al. · 3 Dec 2026** · [Theorem F.2, p. 53](<https://arxiv.org/pdf/2610.32887v2#page=53>) — The open-loop hardness construction uses uninformative predictions and stochastic outcomes. A rolling controller with exact observations makes a different choice.

To specify a finite input, give the independent time slices as explicit finite joint outcome lists with rational probabilities and rewards. Fix lexicographic tie breaking. These encoding and threshold conventions make the conjecture precise. The question concerns optimizing over the specified controller class.

## Source

Nadav Merlis · [Reinforcement Learning with Multi-Step Lookahead Information Via Adaptive Batching](<https://arxiv.org/pdf/2601.10418v1#page=8>) · arXiv 2601.10418v1 · Section 6, conjecture on optimal values, p. 8.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-054) · [All questions](../../../README.md)
