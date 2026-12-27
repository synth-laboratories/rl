# FRL-315 · When the hardest bandit can change with the budget

For independent unit-variance Gaussian arms with a unique best label, let $H$ be the sum of the inverse squared gaps. The normalized error rate is $(H/T)\log(1/p)$, where $p$ is the probability of a wrong recommendation after $T$ pulls. The pointwise criterion takes a budget limit at each fixed mean vector, then compares instances. The uniform criterion lets the mean vector change with the budget. Denote their optimal rates by $R_K$ and $U_K$. [Komiyama, Tsuchiya and Honda, original question](https://arxiv.org/pdf/2206.04646v1#page=10)

## The same rate at three arms

For $K=3$, $U_3=R_3=7/64$. At every integer $T\ge3$, one rule has
$$
p(T,\mu)\le\frac{199}{200}\exp\!\left(-\frac{7(T-2)}{64H(\mu)}\right)
$$
on every unique-best mean vector. At $T=16m+2$, the rule samples every arm $2m$ times, then takes $5m+1$ pairs of pulls. Each pair samples the two largest current empirical means. An arm can return after missing a pair. The proof controls small, intermediate and large values of $T/H$, including the case where the success probability is small.

## More arms and fewer batches

Both unrestricted rates are asymptotic to $1/(2\log K)$ as $K\to\infty$, after taking the budget limit at each $K$. Exact equality for each fixed $K\ge4$ remains unresolved in the manuscript. A finite-budget characterization shows that any strict loss would have a finite weighted decision problem as a witness.

With at most $B$ batches, all counts for a batch must be determined before its observations arrive. At fixed $B$, the rates scale as $U_{K,B}=\Theta_B(K^{-1/B})$ and $R_{K,B}=\Theta_B(K^{-1/d_B})$, where $d_0=0$, $d_1=1$, and $d_b=1+d_{b-1}+d_{b-2}$. Three batches therefore give powers $-1/3$ and $-1/4$. A separate converse shows that two batches fall strictly short of the unrestricted pointwise rate for every $K\ge3$, even with arbitrary terminal recommendations.

## Evidence

The [manuscript](manuscript.md) proves the Gaussian probability bounds and limiting results. The [formal scope](review/scope.md) maps 105 Lean propositions, including the deterministic energy required for any error of the capped pair rule. The [exercise](exercise.md) derives that energy in the direct comparison case and accounts for the integer budget. The [literature review](review/literature.md) compares earlier pointwise, uniform and batched results. Human technical review is pending. Priority remains unestablished.
