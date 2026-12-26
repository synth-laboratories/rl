# What is the exact rate-distortion curve D_e(B) for B-bit finite-memory control in general discounted POMDPs beyond contractive filters?

**The general curve remains open. A support-preserving predictive quantizer gives an upper bound beyond the TV condition $\gamma\Lambda_\delta<1$, and a single-stage cardinality bound sharpens the decision-witness converse.** We obtain exact curves for an exogenous-reveal family and for a controlled active-probe family at high probe cost. The general controlled converse continues to depend on the controller's trajectory law.

*Partial result for FRL-787. Human technical review is pending. No priority claim is made.*

## Partial results across both parts of FRL-787

1. **Predictive upper bound.** Exact Bayes correction is nonexpansive in Hilbert distance on a common support, even with zero likelihoods. A support-closed codebook of at most $2^B$ representatives gives a recurrence $h_{t+1}\le\tau h_t+\eta_h$ with $\tau\le1$. The value bound sums it with discount $\gamma$, so it allows $\tau=1$. For positive transitions, an initial prior in the convex hull of transition rows, and $d=|\mathcal S|-1\ge1$, a log-ratio grid gives $D_e(B)=O(2^{-B/d})$ as an upper bound. Its grid width is governed by the joint diameter across actions. The one-step AIS residual gives a second upper certificate for a given finite summary that can pool supports.
2. **Single-stage converse.** With $J=2^B$ and conditional witness probabilities $p_{(1)}\ge p_{(2)}\ge\cdots$, the least relaxed classification error is $\sum_{i>J}p_{(i)}$. This strengthens the source's Fano relaxation when this error is positive for a given witness and controller. A facility-location LP gives a corresponding lower bound with general Bellman action losses. The conditional action choices in a single-stage relaxation may be incompatible across times.
3. **Exact families.** For a rule drawn from $w$, revealed initially and independently refreshed and revealed with probability $p$ each later step, the gap is $\gamma(1-p)(1-W_K)/(1-\gamma)$, with $W_K$ the mass of the top $K=\min(2^B,|\operatorname{supp}w|)$ rules. In the controlled model, the rule is revealed only after a probe that survives the next transition. Writing $\beta=\gamma(1-p)$ and $c$ for the probe cost, when $c\ge1+\beta$,
   $$
   D_e(B)=\frac{1}{1-\gamma}
       \min\big((1-w_1-c(1-\beta))_+,\ \beta^2(1-W_K)\big).
   $$
   A controller either guesses the prior mode throughout or probes once per epoch and retains the top rules. For lower probe costs, repeated probing can improve the achievable value, and the manuscript gives upper and lower bounds.
4. **Noisy beacon–odometry.** The posterior after $r$ erased motion increments is a shift of their $r$-fold convolution. Conditioning on $r$ sharpens the lower bound. If the memory cardinality divides the cycle size, the same fixed quotient shift on every erasure maximizes the relevant coset mass at every $r$. This gives an improved controller in some regimes and an explicit upper bound. The five-position, one-bit noiseless example has a positive extra loss of at least $\gamma^3(1-q)^3/45$ beyond the original counting bound.

## Comparison with prior work

Kutay, Eryilmaz, and Shroff already derive the decision-witness framework, use cardinality for the uniform tracking example, and give a matching quotient controller in the noiseless divisible case. The support-closed codebook replaces their regularized TV argument with projective geometry. The uniform counting step becomes a conditional nonuniform tail bound. The episodic probe analysis exploits controlled sensing and carries a recursive budget converse with it. Classical projective contraction, sharp TV–Hilbert comparison, approximate information states, finite-alphabet coding and facility-location relaxations are prior ingredients. [Primary paper](https://arxiv.org/pdf/2611.03414v1), [literature review](review/literature.md).

The Lean declarations formalize finite-space, scalar, and combinatorial pieces. The POMDP trajectories, feasible controller tables, and value comparisons are justified in the [manuscript](manuscript.md). See the [scope review](review/scope.md) for the target-by-target boundary.
