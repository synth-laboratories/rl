# Can peer scores make learning raters settle on a common relabeling of three signals?

FRL-586 · Revision 1 · Open question · Adapted from the formulation of 8 Aug 2022 · [FrontierRL](https://frontierrltheory.com/questions/frl-586.html)

Learning theory › Online peer prediction · Two adaptive raters with no ground truth · Almost-sure common-permutation stabilization

Two raters learn how to report private signals from payments based only on their reports. Can one scoring rule make both settle on truthful reporting up to the same relabeling?

## Formulation

Let D={1,2,3}. At each round t, the signal pair (Xₜ,Yₜ) is drawn independently from the same unknown full-support law P on D². The smallest diagonal probability exceeds the largest off-diagonal probability. Also require P(i,j) minus the product of the corresponding marginal probabilities to be positive on the diagonal and negative off it. For one finite integer k ≥ 1, a mechanism consists of deterministic maps Mₜ taking the last min(k,t) ordered report pairs to two scores in [−1,1], which may differ by rater. The maps may vary with t. Choose the mechanism before P. Before seeing the current signals, the raters draw Fₜ and Gₜ from the 27 maps D→D. The draws are independent conditional on the full joint past and use fresh private randomness independent of the signal stream. They report Fₜ(Xₜ) and Gₜ(Yₜ) simultaneously, and both reports then become public. Each rater uses only its own past signals and the past report pairs to score each candidate map. In every past scoring window, substitute that candidate map on every one of the rater's own signals and hold all peer reports fixed. Each rater uses unit-rate Hedge, drawing maps with probabilities proportional to the exponential of these cumulative counterfactual scores, which start at zero.

$$
\exists k\ge1\ \exists(M_t)\ \forall P\quad \Pr_P[\exists T<\infty\ \exists\pi\in\operatorname{Sym}(D)\ \forall t\ge T,\ F_t=G_t=\pi]=1
$$

Does a single finite window and sequence of scoring maps work for every admitted signal law? With probability one, the realized maps must eventually equal the same permutation on all three labels. The permutation and the stabilization time may depend on the realized history.

## What the evidence establishes

- **Feng et al. · 14 Nov 2026** · [Definition 2.3, p. 4, Theorem 3.1, p. 5, Theorem 4.1, p. 7, and Appendix D.1, p. 22, p. 7](<https://arxiv.org/pdf/2208.04433v4#page=7>) — With binary signals, sequential correlated agreement gives almost-sure stabilization under the paper's correlation condition for specified cumulative-reward learners, including fixed-rate Hedge. The theorem uses a summable bound on departures from a uniquely leading option. Theorem 3.1 shows that general no-regret play does not ensure stabilization.
- **Shnayder et al. · 17 Jun 2016** · [Theorem 4.4, p. 12, and Theorem 5.2, p. 14, p. 12](<https://arxiv.org/pdf/1603.03151v2#page=12>) — In categorical worlds a multisignal agreement mechanism is strongly truthful and strictly proper. General correlated agreement gives informed truthfulness for broader laws. Those guarantees compare the expected scores of fixed strategies across tasks.
- **Yu & Zhang · 18 Dec 2026** · [Theorem 3.7, p. 6, and Section 5.2, pp. 9–11, p. 6](<https://arxiv.org/pdf/2612.31719v1#page=6>) — Cheap-source audits can give high long-run expected truthful frequency for asynchronous log-linear learners when there is a positive potential gap. The theorem concerns expected stage payoffs and uses an additional audit signal.
- **Witt et al. · 9 Dec 2026** · [Proposition 3.3, p. 6](<https://arxiv.org/pdf/2605.04747v2#page=6>) — Under the categorical sign condition, a common relabelling maximizes expected score among pairs of fixed deterministic maps. This leaves the behavior of two adaptive Hedge learners unresolved.

The question specializes nonbinary truthful convergence to three labels, the categorical covariance signs and two unit-rate Hedge learners. The mechanism sees only report pairs. The target concerns eventual realized play on the full label set and allows an arbitrary shared naming convention.

## Source

Shi Feng, Fang-Yi Yu, Yiling Chen · [Peer Prediction for Learning Agents](<https://arxiv.org/pdf/2208.04433v4#page=10>) · arXiv 2208.04433v4 · Section 6, final paragraph, p. 10. See Section 2 and Definition 2.3, pp. 3–4, Section 3, p. 5, for counterfactual rewards, and Section 5 and Appendix D.1, pp. 10 and 21–22, for Hedge.

[ArXiv v1, 8 August 2022, Section 6, final paragraph, p. 10](<https://arxiv.org/pdf/2208.04433v1#page=10>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-586) · [All questions](../../../README.md)
