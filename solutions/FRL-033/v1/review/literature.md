# Prior work · FRL-033 v1

**Priority remains unestablished.** The general test uses compactness and interval bounds. The distinguishing claims to compare are the pairwise dominance condition, the description of all optimizers including ties, and the loss bound in terms of code affinity.

## Where the problem comes from

[Rakelly’s dissertation, §2.6](https://www2.eecs.berkeley.edu/Pubs/TechRpts/2020/Archive/EECS-2020-224.pdf#page=25) asks which restrictions on the environment restore sufficiency. The [BAIR article’s conclusion](https://bair.berkeley.edu/blog/2021/11/19/mi-sufficiency-analysis/#conclusion) specifies inverse and state information. [Rakelly et al., Proposition 3](https://proceedings.neurips.cc/paper_files/paper/2021/file/dd45045f8c68db9f54e70c67048d32e8-Paper.pdf#page=6) already give a failure of inverse information. Another counterexample alone would leave the question open.

The board fixes one lag, a finite code alphabet, equality of whole code distributions and a next-state reward. The [supplement, Eq. 21](https://proceedings.neurips.cc/paper_files/paper/2021/file/dd45045f8c68db9f54e70c67048d32e8-Supplemental.pdf#page=3) uses this reward timing in a forward-information argument. The present formulation makes its own infinite-horizon and control conventions explicit.

## Related representations

- [Allen et al., Theorem 1](https://arxiv.org/pdf/2106.04379#page=7) and [Appendix D.2](https://arxiv.org/pdf/2106.04379#page=21) combine inverse posterior preservation with a density-ratio condition for Markov abstractions. The posterior check is closely related to our rectangles. Here we ask when maximizing a single conditional information score forces the needed equalities, and what that implies for values.
- [Hutter and Hansen](https://arxiv.org/abs/2206.01192) study how much one can recover about forward dynamics from inverse models. We take the controlled dynamics and data law as inputs. We do not reconstruct the control kernel from observations.
- [Lamb et al., Theorem 5.1](https://arxiv.org/pdf/2207.08229v2#page=12) analyze latent-state recovery from multiple lags. [Levine, Stone and Zhang, §3.1](https://arxiv.org/pdf/2403.11940v2#page=6) show a problem with the proposed diameter cutoff. Our criterion evaluates one fixed lag, allows stochastic dynamics and only forbids value-changing mergers.
- [Lee, Suh and Lee](https://arxiv.org/abs/2611.32776) contrast plausible actions under a history-conditioned proposal. Their information comparison asks what the next latent state reveals beyond context. [Toso et al.](https://arxiv.org/abs/2610.07540) connect exact action reconstruction to preserving reachable directions. Neither comparison gives the pairwise tradeoff between blurring the present action prior and losing posterior distinctions at a population optimum.

## Decision procedures and limits of the search

There is another route for algebraic inputs. Specify each constant by a polynomial and an isolating interval. The encoder constraints, forbidden equalities and quantifiers over competitors are first-order. The graph of the logarithm on positive arguments is definable using exponentiation. Treat a zero entropy term separately. The existence of a bad maximizer thus reduces to the theory of the real exponential field.

[Berarducci and Gallinaro, p. 2](https://arxiv.org/pdf/2603.08365v3#page=2) discuss the Macintyre–Wilkie decidability result under real Schanuel. [Sutherland’s independent verification report](https://math.mit.edu/~drew/schanuel/) concerns a formal proof of complex Schanuel. Accepting that result and restricting to real inputs supplies the hypothesis. This composite route would decide both answers on explicitly algebraic data in principle. We did not replay that external development or formalize the composite reduction. Our proofs need neither result and make no general efficiency claim.

The search covered the original papers, author discussion, state abstraction, action-conditioned and multi-step prediction, posterior criteria, model reconstruction, public AI answers and formal proofs. We found no exact match for the full statement in this review. Terminology varies, and this was a selective search.
