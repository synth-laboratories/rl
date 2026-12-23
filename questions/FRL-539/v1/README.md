# Can information-directed duels find the winner at optimal expected cost?

FRL-539 · Revision 1 · Open question · Adapted from the formulation of 20 Jun 2026 · [FrontierRL](https://frontierrltheory.com/questions/frl-539.html)

Learning theory › Sequential statistical decision theory · Stochastic dueling bandits · Asymptotic expected comparisons

A pairwise contest can rule out a candidate even when neither contestant is the true winner. An information-directed rule uses such contests to test the most plausible rival. Can this specific rule attain the optimal asymptotic comparison count?

## Formulation

There are K ≥ 2 labeled alternatives. Fix an error probability δ in (0,1). On querying an unordered pair {i,j}, the learner observes one independent Bernoulli comparison, with i beating j with an unknown probability pᵢⱼ in (0,1) and pⱼᵢ=1−pᵢⱼ. One alternative a⋆ beats every other with probability strictly above one half. Every comparison costs one. Use the following choice of the ENDS sampling rule from Algorithm 1. Query each pair once. At each later comparison draw all pair means independently from their Beta posteriors using one independent Beta(1,1) prior per unordered pair and filling in each reverse probability by complementation. With current pair counts Nᵢⱼ and any matrix q, put Sᵢ(q)=Σⱼ Nᵢⱼ kl(qᵢⱼ,max(qᵢⱼ,1/2)), summing over j≠i. Choose the alternative with the smallest Sᵢ on the posterior draw and the rival with the smallest Sᵢ among the others. If that rival is x, query a pair {x,j} with probability proportional to Nₓⱼ kl(qₓⱼ,max(qₓⱼ,1/2)) on the same draw. Break ties by a fixed label order. To stop, calculate the same scores using the empirical means, and return the alternative with the smallest score when the difference between the second-smallest and smallest scores reaches a deterministic threshold.

$$
\limsup_{\delta\downarrow0}\frac{\mathbb E_P[\tau_\delta]}{\log(1/\delta)}\le\frac{1}{\Gamma(P)}
$$

Is there one threshold schedule depending only on K, elapsed comparisons and δ such that the rule stops almost surely at time τδ, returns a⋆ with probability at least 1−δ for every admissible matrix P and satisfies the displayed bound for each fixed P? To compute Γ(P), replace N by weights w on the unordered pairs in the score formula and use the true P. Take the minimum score among alternatives other than a⋆ and then maximize over nonnegative w summing to one. Here kl is Bernoulli relative entropy.

## What the evidence establishes

- **Wang & You · 20 Jun 2026** · [Section 3.3, Proposition 3 and Remark 5, and Section 4.3 on pp. 14–15, p. 12](<https://arxiv.org/pdf/2606.21889v1#page=12>) — The paper specializes the restricted likelihood ratio and information-directed rule to Condorcet identification. Its numerical comparison uses a heuristic threshold and leaves the asymptotic guarantee open.
- **Gharat et al. · 24 Sept 2026** · [Theorems 2–3, with Lemma 1 and Theorem 1 on pp. 3–4, p. 7](<https://arxiv.org/pdf/2609.30360v1#page=7>) — Lemma 1 gives the comparison lower bound. A different algorithm tracks a target allocation and forces exploration. Its probability of stopping with a wrong answer is at most δ. Its asymptotic cost bound is almost sure, while the question asks about expected cost for ENDS.
- **Saad et al. · 9 Nov 2026** · [Theorem 2.1, with Proposition 3.1 and Theorem 3.2 on p. 9, p. 8](<https://arxiv.org/pdf/2603.15189v2#page=8>) — Elimination gives finite-confidence comparison bounds that use the full gap matrix. These bounds address high-probability budget and do not determine the leading expected-cost coefficient of this sampling rule.
- **Qin & You · 27 May 2025** · [Theorems 2 and 3, pp. 10 and 16, p. 10](<https://arxiv.org/pdf/2310.19319v3#page=10>) — For Gaussian best-arm identification, the paper analyzes top-two sampling and gives an expected stopping bound under strong allocation convergence and a unique positive optimizer. Each sample there observes one arm.

Keep the posterior sampling and comparison selection fixed. Only the stopping threshold may be chosen. The prior and unit costs specify one concrete Condorcet case of the authors’ general question.

## Source

Qiaoqiao Wang, Wei You · [Ranking-and-Selection with Multiple Correct Answers and Non-Answerable Estimates](<https://arxiv.org/pdf/2606.21889v1#page=15>) · arXiv 2606.21889v1 · Section 5, first open direction, specialized to Section 3.3, p. 15.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-539) · [All questions](../../../README.md)
