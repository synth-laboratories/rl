# FRL-800 · Sharp particle counts for myopic filtering

With exact process values and bounded action likelihood ratios, multinomial SMC has worst-case total variation error of order $\min\{1,H/N\}$ for the law of one returned trajectory. Rejection sampling with exact process values returns the target law. Under the average coverage condition, the two named filters instead have short-horizon powers that differ by algorithm and depth. At long horizons both errors have order $\min\{1,H/(\sqrt{N}\log(eN))\}$. [Manuscript, equation (1)](manuscript.md)

The long-horizon rate also holds for the full myopic class once $H$ exceeds a constant times $\log^2(eN)$. That lower bound hides future target paths from every rule restricted to retaining at most $N$ prefixes with ancestry. With full current-layer access the best such filter has exponentially small error at each fixed short horizon. The bounds give exact values at $H=2,3$. [Manuscript, equations (M) and (12)](manuscript.md)

A separate pathwise bound allows a high likelihood ratio on a small set of target paths. A useful-output bound explains why strongly selective process scores can find a correct answer even when the output law has large total variation error. Particle budgets count retained particles. Rejection acceptance rates can determine running time separately. [Manuscript, equations (9) and (10)](manuscript.md)

The [verification scope](review/scope.md) distinguishes the checked exact-verifier result from statistical extensions proved in the manuscript. The [exercise](exercise.md) derives a ratio estimate, and the [literature review](review/literature.md) records the related particle-bias and conditional SMC work. Human technical review is pending. Priority remains unestablished.
