# FRL-050 · Adapting to the gap costs a logarithm

## The fixed-budget answer

**No.** With a deterministic budget of $T$ pulls, even a learner told that exactly a quarter of the reservoir is optimal must lose a factor of order $\log T$ in the exponent on some reservoir. Three Bernoulli means suffice. For any proposed $c,C>0$, one finite family of such reservoirs defeats $C\log(eT)\exp(-cTp\Delta^2)$ at every sufficiently large budget. The reservoir witnessing the failure can vary with the budget. The impossibility also holds with any polynomial prefactor. [Manuscript §§1–2](manuscript.md#1-results-and-conventions) · [de Heide et al., §1.2](https://arxiv.org/pdf/2103.12452v2#page=3)

## Trading error exponents across gap scales

At dyadic scale $j$, let $k_j=4^j$ and $\Delta_j=\tfrac12\tanh(2^{-j})$. If $e_j$ is the same policy's probability of recommending an inferior arm on reservoir $j$, then
$$
\sum_{k_j\le pT} k_j\log(1/e_j)\le31pT .
$$
All scales share a fair-bit reference experiment. Stopping each arm's quadratic and quartic score at its scale makes the information costs summable against the same $T$ pulls. The recommendation has its own selection cost in this comparison. [Manuscript §2](manuscript.md#2-a-likelihood-bound-under-one-common-experiment)

Conversely, with any preassigned nonnegative weights $w_{T,j}$ summing to at most one, one policy attains $e\le C\exp(-cTp\Delta^2w_{T,j})$ throughout gap band $j$. It uses the budget and the weights, with $p$ and $\Delta$ unknown. Equal weights yield $e\le C\exp[-cTp\Delta^2/\log(eT)]$. For pointwise rates, a common positive multiple of a prescribed profile is attainable on every fixed instance exactly when the profile is summable. Each band can receive a positive rate. A rate proportional to $p\Delta^2/\log(e/\Delta)$ across all bands would require a harmonic profile. [Manuscript §§1, 3–4](manuscript.md#1-results-and-conventions) · [de Heide et al., v1, pp. 10–11](https://arxiv.org/pdf/2103.12452v1#page=11)

## When fresh comparisons help

If the mean of a fresh reward lies at least $h\Delta$ above the highest inferior mean, a comparison with a new arm supplies an additional exponent of order $Th^2\Delta^2$ for $0<p\le1/4$ and $0\le h\le p$. A matching family shows how this term adds to the shared allowance across scales. With exactly two mean levels, a fresh-arm comparison walk has a log-free exponent at each fixed $p\in(0,1)$. [Manuscript §5](manuscript.md#5-why-two-means-can-be-easier)

## Evidence

Lean checks the simultaneous lower bound for adaptive randomized decisions and the impossibility with either a logarithmic or polynomial prefactor. The manuscript proves the matching tournament construction, the pointwise attainability criterion and the transition for imbalanced reservoirs. The [verification scope](review/scope.md) identifies the checked claims and supporting lemmas. The [exercise](exercise.md) works through the stopped likelihood calculation, and the [literature review](review/literature.md) compares the earlier results. Human technical review is pending. Priority remains unestablished.
