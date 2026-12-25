# What is the exact capacity and high-deletion scaling constant of the binary i.i.d. deletion channel?

FRL-669 · Revision 1 · Open question · Adapted from the formulation of 16 Sept 2026 · [FrontierRL](https://frontierrltheory.com/questions/frl-669.html)

Partial observability › Information theory · Binary i.i.d. deletion channel · Exact capacity and high-deletion limit

Sixty years after Dobrushin proved the capacity of the binary i.i.d. deletion channel exists, 2026 computer-assisted and Lean-verified bounds enclosed C(d) within 0.0095 bits globally and proved C(d) ≤ (1−d)/4 for d ≥ 13/20. Yet neither an exact formula for C(d) nor the exact high-deletion limit λ^* in [0.1185, 0.25] is known.

## Formulation

In the binary i.i.d. deletion channel with deletion probability d in (0, 1), each input bit of X^n in {0, 1}^n is independently deleted with probability d and transmitted unchanged with probability 1 − d, yielding a subsequence Y in {0, 1}^(≤n) without position markers. The Shannon capacity is the multi-letter limit C(d) = lim_{n→∞} (1/n) sup_{P_{X^n}} I(X^n; Y), and the feedback capacity C_fb(d) corresponds to an average-reward continuous-belief POMDP maximizing directed information rate.

$$
C(d)=\lim_{n\to\infty}\frac{1}{n}\sup_{P_{X^n}} I(X^n;Y),\qquad \lambda^*:=\lim_{d\to 1^-}\frac{C(d)}{1-d}\in[0.1185,\; 0.25].
$$

Determine an exact single-letter or finite-dimensional dynamic-programming characterization of C(d) (and of feedback capacity C_fb(d)) for d in (0, 1), determine the exact high-deletion scaling constant λ^* = lim_{d→1^-} C(d)/(1−d), and establish whether C_fb(d) strictly exceeds C(d) across (0, 1).

## What the evidence establishes

- **Soysal · 11 Sept 2026** · [Abstract, p. 1, and Theorem 1.1, p. 3, p. 3](<https://arxiv.org/pdf/2609.13351v1#page=3>) — Establishes a Lean-formalized converse bound proving C(d) ≤ (1−d)/4 for all d in [13/20, 1) using a six-bit right-to-left predictive context.
- **Papailiopoulos · 16 Sept 2026** · [Abstract, p. 1, and Table 2, p. 7, p. 1](<https://arxiv.org/pdf/2609.19412v1#page=1>) — Encloses the binary deletion channel capacity uniformly within 0.0095 bits per channel use across all d in (0, 1) via computer-assisted lower and converse bounds while noting exact capacity remains open.
- **Khodaiemehr et al. · 21 Sept 2026** · [Section 1, pp. 1–3, and Section 6, p. 18, p. 2](<https://arxiv.org/pdf/2609.24908v1#page=2>) — Improves constructive run-length lower bounds by optimizing arbitrary finite-support run-length distributions over infinite-blocklength functionals while noting no closed-form capacity formula is known.

Finite-window numerical upper and lower enclosures (even within 0.0095 bits) and asymptotic bounds on restricted input families do not determine an exact formula for C(d) or pin down the exact constant λ^*.

## Source

Dimitris Papailiopoulos · [Binary Deletion Channel Capacity to Within One Hundredth of a Bit](<https://arxiv.org/pdf/2609.19412v1#page=7>) · arXiv 2609.19412v1 · Abstract, p. 1, Table 2, p. 7, and Section 14.3, p. 13.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-669) · [All questions](../../../README.md)
