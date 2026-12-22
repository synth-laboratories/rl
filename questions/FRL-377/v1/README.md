# Does a single belief threshold always suffice for a collapsing bandit?

FRL-377 · Revision 1 · Conjecture · Posed 5 Jul 2020 · [FrontierRL](https://frontierrltheory.com/questions/frl-377.html)

Partial observability › Belief index policies · Binary hidden Markov arm · Threshold optimality

A single intervention both influences a hidden state and reveals it. Must optimal intervention simply pick a side of a belief threshold?

## Formulation

One arm has hidden states i=0,1. Let p_i^q be the chance of next state 1 from i under passive q=p or active q=a. All entries are in (0,1), with p_0^q strictly below p_1^q and p_i^p strictly below p_i^a. Activation reveals the current state before transition. Passivity reveals nothing. The expected current reward is belief b=Pr(state 1), plus subsidy m∈R if passive. Fix discount β∈(0,1), write V_m for the infinite-horizon optimal value, and put f(b)=p_0^p+(p_1^p−p_0^p)b. The active advantage is D_m(b)=β[(1−b)V_m(p_0^a)+bV_m(p_1^a)−V_m(f(b))]−m. Use the reachable belief set B={f^j(p_i^a): i=0,1; j=0,1,…}, where f^j is j-fold composition.

$$
\nexists\ b_1,b_2,b_3\in B:\ b_1<b_2<b_3,\ D_m(b_1)<0,\ D_m(b_2)>0,\ D_m(b_3)<0
$$

Does the exclusion hold for all admissible transition pairs, subsidies and discounts? Strict preferences allow either action at ties. The active advantage, defined using the discounted value function on the full belief interval, is concave in belief. The forbidden pattern on the two reachable chains obstructs the existence of an optimal single-threshold policy there. The untruncated stationary discounted chains are an editorial convention consistent with the Bellman dynamics of the source, whose finite representation uses chains of length T.

## What the evidence establishes

- **Mate et al. · Dec 2020** · [Theorem 1 and Definition 2, p. 4](<https://proceedings.neurips.cc/paper/2020/file/b460cf6b09878b00a3e1ad4c72344ccd-Paper.pdf#page=4>) — In the authors’ finite belief-chain representation, optimal forward or reverse threshold policies at every subsidy imply indexability, the property supporting one intervention index per belief.
- **Mate et al. · May 2021** · [Theorems 3–4 and Corollaries 1–2, p. 6](<https://amulyayadav.github.io/aasg2021/AASG_2021_paper_11.pdf#page=6>) — Writing Δ_q=p_1^q−p_0^q, a later result guarantees a single-threshold optimum for every subsidy when Δ_p+Δ_a≤1/β. When their sum is at most one, it covers every discount.
- **Niño-Mora & García · 15 Jun 2026** · [Theorem 2, p. 11](<https://arxiv.org/pdf/2601.06976v2#page=11>) — A related two-state adherence model has discounted threshold-indexability and a closed-form index. Its activation resets the belief to a fixed value and changes the current reward.
- **Meshram et al. · 28 Oct 2026** · [Theorem 1, p. 6](<https://arxiv.org/pdf/2610.36733v2#page=6>) — A three-state extension derives a sufficient threshold condition from monotone-likelihood-ratio and action-dependent reward-gap assumptions.

The question is about the stationary discounted model on the two reachable chains. An average-reward criterion, arbitrary initial beliefs, or imperfect revelation of the state would require separate analysis.

## Source

Aditya Mate, Jackson A. Killian, Haifeng Xu, Andrew Perrault, Milind Tambe · [Collapsing Bandits and Their Application to Public Health Interventions](<https://proceedings.neurips.cc/paper/2020/file/b460cf6b09878b00a3e1ad4c72344ccd-Paper.pdf#page=7>) · NeurIPS 2020 · Section 4, Conjecture 1, p. 7.

[Original formulation · July 2020 preprint, p. 6](<https://arxiv.org/pdf/2007.04432v1#page=6>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-377) · [All questions](../../../README.md)
