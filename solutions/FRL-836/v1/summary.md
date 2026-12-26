# FRL-836 · What it costs to learn which gaps matter

## Fixed confidence

For independent unit-variance Gaussian arms with means in $[0,1]$ and a unique best arm, let $L=\log(1/\delta)$, $H=\sum_{i\ne *}\Delta_i^{-2}$ and $D=\max_{i\ne *}\Delta_i^{-2}$. Let $\mathcal E$ be the entropy of the inverse-squared gap mass across dyadic bands and $\ell(D)=\log(e+\log(e+D))$. For $0<\delta\le 1/10$, one sound policy has
$$
\mathbb E_\mu\tau\le c^*L+C\{H[\log(eL)+\mathcal E]+D\ell(D)\},
$$
with a universal $C$. The leading coefficient is the Gaussian characteristic time in the lower bound $c^*(L-\log 4)$. A low-precision procedure locates useful sample scales and a separate comparison stage sharpens the certificate. Sampling is driven by those comparisons without a forced-exploration rule tied to a power of the clock. [Bandit Algorithms, Theorem 33.5 and Notes 5, 7 and 9](https://tor-lattimore.com/downloads/book/book.pdf#page=416) · [Gap Entropy and Almost Instance-Wise Optimal Best-Arm Identification, Theorem 2.2](https://arxiv.org/pdf/2609.13703v1#page=5)

For prescribed dyadic multiplicities every sound algorithm has a hard instance that pays a half-log confidence penalty and an entropy cost after the leading term. The entropy statement allows the multiplicities to vary by a factor of two. The half-log bound holds with the exact multiplicities. For two arms $c^*=8/\Delta^2$, and when $\delta$ is fixed, knowing that $\Delta\in[2^{-G},1]$ gives a worst normalized cost of $(1-2\delta)[\log G+\tfrac32\log\log G]+O(1)$ as $G$ grows. A single policy covering all scales has the larger coefficient $5/2$ in the bracket, with a matching obstruction somewhere in each block of dyadic band indices $e^u\le j\le e^{2u}$ for $u\ge1/\delta$. The manuscript gives expressions with additive constants uniform jointly in the confidence and scale range.

## Fixed budget

A gap profile determines an orbit over unknown arm labels and common shifts. For arbitrary real Gaussian means, a Bellman recursion gives the exact worst-orbit value of any nonnegative weighted sum of tail risks across profiles. Its supporting inequalities characterize which risks one policy can attain together. Summing tails with gap increments gives expected simple regret. A finite linear program approximates the attainable region relatively, even for exponentially small risks, with polynomial work for fixed arm count and the stated input bounds. A game in which each sample receives a scalar reply gives the simultaneous exponential rates and explicit finite-budget comparisons. With three arms and two pulls, two thresholds can require different recommendations on a set of positive probability.

For each fixed arm count, a convex minimization followed by a scalar root gives each successive rank weight. Their sum is the exact worst-instance price of competing with the static empirical-winner exponent, and the same recursion with a different constraint gives the inverse-gap-normalized price. Limits are taken at each fixed unique-best instance before comparing instances. The attaining policy can sample an arm again after it leaves the sampled set. At three arms the static price is $(1+\sqrt 2)/2$ and the optimal pointwise error exponent multiplied by $H$ is $7/64$ in the worst case.

## Evidence

The [manuscript](manuscript.md) proves the stochastic statements. The [verification scope](review/scope.md) describes 190 Lean propositions, including the signed prefix-mean identity and a conditional pathwise cost bound for ranked sampling. The [exercise](exercise.md) explains why negative variance contributions must be paid for, and the [literature review](review/literature.md) gives related bounds, decision problems and sharp constants. Human technical review is pending. Priority remains unestablished.
