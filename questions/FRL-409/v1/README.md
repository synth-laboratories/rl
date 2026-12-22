# How much can seeing inputs one at a time increase failed rounds?

FRL-409 · Revision 1 · Open question · Posed 3 Sept 2022 · [FrontierRL](https://frontierrltheory.com/questions/frl-409.html)

Learning theory › Temporal credit assignment · Binary online prediction · Mistaken rounds

A learner makes several binary predictions before receiving a single bit saying whether its entire answer was correct. How much does it help to see all the inputs before making any predictions?

## Formulation

Fix an integer r≥1 and a learner-known finite class F of at least two distinct functions from X to {0,1}. An adversary fixes an unknown f in F. Each round contains r inputs. In the sequential protocol the adversary reveals an input, receives the learner’s binary guess and then chooses the next input. In the batch protocol the adversary supplies all r inputs before the learner produces its r guesses. In either protocol the only feedback is whether every guess agrees with f. A round containing any wrong guess counts as one mistake. Let M_seq(F,r) and M_batch(F,r) be the smallest worst-case total numbers of failed rounds over deterministic learners with arbitrary computation and adaptive inputs.

$$
C_r=\sup_{X,F:\,2\le |F|<\infty}\frac{M_{\mathrm{seq}}(F,r)}{M_{\mathrm{batch}}(F,r)}
$$

Find the sharp dependence of C_r on r, including the factors beyond its known exponential scale. The numerator is the authors’ delayed ambiguous reinforcement cost. The denominator uses their all-inputs-at-once model. Taking a supremum over finite binary classes is an editorial convention based on Sections 2–3.

## What the evidence establishes

- **Auer & Long · Sept 1999** · [Theorems 4.8–4.9, p. 25](<https://link.springer.com/content/pdf/10.1023%2FA%3A1007614417594.pdf#page=25>) — For two inputs, a finite binary class exhibits a strict penalty for sequential revelation. For any binary class, its sequential cost is at most 2 ln(2r) times 2^r times its ordinary immediate-feedback mistake bound.
- **Feng et al. · 3 Sept 2022** · [Theorem 9 (p. 6), Theorems 3 and 7 (pp. 3, 5), p. 6](<https://arxiv.org/pdf/2209.01366v1#page=6>) — The maximum ratio has exponential scale 2^{r(1+o(1))}. For monotone binary threshold classes of growing size, the batch upper bound and sequential lower bound give C_r ≥ (2^r−1)/(r+1).
- **Geneson & Tang · 17 Jan 2024** · [Theorem 5.2, p. 13](<https://arxiv.org/pdf/2401.05794v2#page=13>) — As r grows, the sequential cost is at most (1+o(1)) 2^r ln r times the ordinary immediate-feedback mistake cost. The latter is bounded by the batch cost, so the same factor is an upper bound on C_r.

Revealing the location of any mistake, allowing stochastic labels or optimizing expected mistakes for randomized learners changes the feedback or guarantee.

## Source

Raymond Feng, Jesse Geneson, Andrew Lee, Espen Slettnes · [Sharp bounds on the price of bandit feedback for several models of mistake-bounded online learning](<https://arxiv.org/pdf/2209.01366v1#page=16>) · arXiv 2209.01366v1 · Section 6, Future Work, first paragraph, p. 16.

[Original formulation · September 2022 preprint, p. 16](<https://arxiv.org/pdf/2209.01366v1#page=16>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-409) · [All questions](../../../README.md)
