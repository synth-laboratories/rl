# Can we decide in polynomial time whether a committed negative-inspection contract meets a utility threshold?

FRL-582 · Revision 1 · Open question · Adapted from the formulation of 17 Mar 2026 · [FrontierRL](https://frontierrltheory.com/questions/frl-582.html)

Optimization › Contract design · Hidden effort and costly outcome inspection · Exact utility threshold

A provider chooses how much effort to spend without telling the customer. After seeing a coarse score, the customer can pay for a second noisy evaluation that may lower the transfer. Can the customer efficiently decide what utility this contract can achieve?

## Formulation

The input gives finite probability tables, weakly ordered nonnegative provider action costs, nonnegative inspection costs, customer rewards and a threshold τ. All numbers are rational with binary-encoded numerators and denominators, and all table dimensions may grow. Action i draws a coarse signal k from row i of q⁰ and then a refined outcome j from row i of qᵏ. Each table has nonnegative rows that sum to one. Each satisfies weak monotone likelihood ratios in the given row and column orders. For any two ordered rows i before i′ and columns a before b, the product of entries (i,a) and (i′,b) is at least the product of entries (i,b) and (i′,a). Before the action, the customer commits to inspection probabilities pₖ in [0,1], skip transfers sₖ ≥ 0 and inspected transfers tₖⱼ between zero and sₖ for every k and j. After observing k, the customer inspects with probability pₖ using a separate random draw. It pays sₖ if it skips inspection, or pays the inspection cost to see j and then transfers tₖⱼ. The provider maximizes expected transfer minus action cost, with ties favoring the customer. The customer counts the reward of (k,j) even when j is unobserved. For contract C, let U(C) be expected customer reward minus expected transfers and inspection costs at the induced action.

$$
\max_{C\in\mathcal{C}} U(C)\ge\tau
$$

Can one deterministic algorithm decide the displayed inequality for every input in time polynomial in its bit length? The feasible set 𝒞 consists of all committed contracts satisfying the transfer cap. The contract variables are allowed to take real values.

## What the evidence establishes

- **Saig et al. · 2 Jul 2026** · [Section 3, p. 3, Section 5.2, p. 6, Section 5.3, p. 7, and Appendix D.1, p. 13, p. 6](<https://arxiv.org/pdf/2603.17212v2#page=6>) — Fixing the inspection probabilities leaves a linear program in the transfers. Theorem 5.3 gives attainment with committed negative inspection, and Theorem 5.4 shows that deterministic inspection can induce the same set of actions. Corollary 5.2 computes the supremum when commitment is retained and the transfer cap is removed. Theorem 5.5 gives constant-factor approximation hardness for the variants without inspection commitment.
- **Ezra et al. · 26 Nov 2025** · [Section 7, Theorem 7.3, p. 23, p. 23](<https://arxiv.org/pdf/2402.16553v2#page=23>) — A related model admits additive approximation when inspection-set costs are submodular and available by value query. The inspection tests whether the chosen hidden action belongs to a selected set.
- **Velasevic et al. · 16 Oct 2026** · [Section 4, Theorems 1–2, pp. 5–6, and Section 4.1, p. 6, p. 6](<https://arxiv.org/pdf/2610.22781v1#page=6>) — An anytime contract preserves incentives for a choice between two routers across customer stopping rules. Its computational result uses a given representation of signal histories.

This is the utility-maximizing branch with one possible follow-up check, signal-dependent refined laws and the weak likelihood-ratio promise. The threshold test compares exact utility over real contracts. The provider's action is chosen endogenously.

## Source

Eden Saig, Tamar Garbuz, Ariel D. Procaccia, Inbal Talgam-Cohen, Jamie Tucker-Foltz · [Adaptive Contracts for Cost-Effective AI Delegation](<https://arxiv.org/pdf/2603.17212v2#page=8>) · arXiv 2603.17212v2 · Section 7, second paragraph on randomized inspections, p. 8. See Section 2, p. 3, for the model, Section 5.2, p. 6, for committed negative inspection, and Appendix D.1, p. 13, for the joint optimization program. The question also appears on PDF p. 8 of arXiv v1 and the ICML 2026 proceedings.

[ArXiv v1, 17 March 2026, Section 7, second paragraph on randomized inspections, p. 8](<https://arxiv.org/pdf/2603.17212v1#page=8>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-582) · [All questions](../../../README.md)
