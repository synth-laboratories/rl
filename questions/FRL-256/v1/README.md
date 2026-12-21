# Does full-domain MaxMinLCB keep its anytime dueling-regret bound?

FRL-256 · Revision 1 · Conjecture · Posed 24 Jun 2024 · [FrontierRL](https://frontierrltheory.com/questions/frl-256.html)

Exploration › Kernel preference bandits · Online pairwise queries · Anytime dueling regret

A kernel dueling bandit chooses two actions and hears which was preferred. The authors proved a regret bound for a game between a leader and a challenger after screening the available actions. They conjecture that the full-domain game keeps the same rate.

## Formulation

Let X be a compact Euclidean action set with a known bounded kernel k whose Mercer eigenfunctions have zero mean under the measure in Proposition 4. The utility f has RKHS norm at most B. Each round reveals a preference bit with conditional mean σ(f(xₜ) − f(yₜ)) for the queried pair, with σ logistic. Use the MaxMinLCB estimate and confidence widths of Corollary 5. In Equation (7), allow both players to optimize over all of X. The leader maximizes the worst-case lower confidence bound on winning, and the follower minimizes that bound against the leader. Cumulative regret Rᴰ(T) sums the average probability that an optimal action beats each queried action, minus 1/2 per round.

$$
\Pr\!\left\{\forall T\ge1:\ R^{\rm D}(T)\le C\beta_T^{\rm D}(\delta)\sqrt{T\gamma_T^{\rm D}}\right\}\ge1-\delta
$$

Here βᴰ is the paper's exploration coefficient and γᴰ is maximum information gain for the difference kernel on pairs. The displayed target interprets the authors' request for a similar guarantee using the order and anytime quantifiers of Theorem 6. The constant may depend on the fixed model and regularization parameters.

## What the evidence establishes

- **Pásztor et al. · Dec 2024** · [Theorem 6, p. 8](<https://proceedings.neurips.cc/paper_files/paper/2024/file/1646e34971facbcda3727d1dc28ab635-Paper-Conference.pdf#page=8>) — With both players restricted to plausible maximizers, the rule attains the displayed anytime order. Section 6.2 evaluates the full-domain rule on a finite grid.
- **Kayal et al. · Jul 2025** · [Theorem 4.1 and Remark 4.3 on the following page, p. 6](<https://raw.githubusercontent.com/mlresearch/v267/main/assets/kayal25a/kayal25a.pdf#page=6>) — For a finite action set, a different batch-elimination rule gives a regret bound of order the square root of the product of query budget and kernel information gain, up to logarithms. The guarantee is for a prescribed budget above a threshold.
- **Xu et al. · Jul 2024** · [Theorem 5.2, p. 7](<https://raw.githubusercontent.com/mlresearch/v235/main/assets/xu24y/xu24y.pdf#page=7>) — An optimistic likelihood-based rule has a continuous-domain bound on cumulative regret in raw utility units. It reuses the previous round's leading action as the next comparison action.

The conjecture concerns the specific full-domain rule applied adaptively, with exact inner and outer optimizations.

## Source

Barna Pásztor, Parnian Kassraie, Andreas Krause · [Bandits with Preference Feedback: A Stackelberg Game Perspective](<https://proceedings.neurips.cc/paper_files/paper/2024/file/1646e34971facbcda3727d1dc28ab635-Paper-Conference.pdf#page=8>) · NeurIPS 2024 · Section 5.2, paragraph following Theorem 6, p. 8.

[Original formulation · June 2024 preprint, p. 8](<https://arxiv.org/pdf/2406.16745v1#page=8>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-256) · [All questions](../../../README.md)
