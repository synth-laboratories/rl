# What the finite proofs establish

The principal statement is `PrimeFit.sign_obstruction_stmt`. It concerns the actual pair of fits for one active coordinate in the bounded version of the question. The second main calculation is `rank_optimum`, a deterministic comparison used in §7. Neither result assumes the high-dimensional approximations in the paper.

## The fits

* An input with $t$ past examples is a real $t$ by $d$ array $X$. Its $i$th column gives all the past labels for target $e_i$. A witness $H$ for `First` satisfies $XHX=X$ and symmetry of both $HX$ and $XH$. The projection and minimum-norm lemmas show that column $i$ of $HX$ interpolates these labels and minimizes squared norm, and that the leverage scores lie in $[0,1]$ and sum to at most $t$. Uniqueness of the entire matrix $H$ is unnecessary.
* With scale $s$ and dual vector $u$, the fitted vector has entries $s_j x_j'u$ and the effective predictor has entries $s_j^2 x_j'u$. Here $x_j$ is a column. The predicate `Solves` requires $X\beta+\lambda u=y$ for the effective vector $\beta$. The identities in `coords`, `zero_minimum` and `ridge_gap` show interpolation and minimum squared norm at zero penalty and minimization of the penalized sum of squares for positive penalty.
* For the two-fit rule the scales are the actual first vector, including its signs. `fits_exist` and `policies_exist` give solutions for arbitrary nonnegative penalties, including dependent columns, zero columns and the empty history. For example one may prescribe zero penalty everywhere, $T=2$ and $d=16$. This meets the first threshold with equality.

## One fixed target and a random path

`signal_control` bounds the fitted target coefficient by one and by $q$ times its leverage, with $q$ as in §2. The result `bias_floor` proves (13a) with denominators cleared. `two_fit_floor` covers a fresh uniform sign row averaged over target coordinates for an arbitrary fixed design.

For the stronger result a path is **all** $T$ rows of signs. Each round of `Sequence` must use only the earlier rows. The second-stage dual and penalty can be different for each possible target and history. These include procedures which receive the target itself. For each fixed coordinate $i$, `exchange` and `leverage_sum` transfer the trace bound by permutations of columns. `path_pairs` pairs paths differing at the fresh entry only, preserving the predictor. Expectations are finite sums divided by the number of paths, which is $2^{dT}$.

For $T>0$, assume $4T^2\le d$ or a positive penalty floor $b$ for this target on every history with $4T^3\le b d^2$. Then `sign_obstruction` proves three inequalities after multiplication by the path count. Expected raw cumulative loss is at least $T/4$. Expected loss with predictions clipped to $[-1,1]$ is at least $T/4$. At least a fraction $1/31$ of paths incur clipped loss at least $T/8$. The improvements to $7T/12$ and $4/45$ in §2 are in prose. The formal statement is for deterministic history rules. Averaging over independent private randomness and the conclusion about the impossibility of a uniform logarithmic bound are in prose.

## A different choice of scales

For arbitrary scores $z$ and a given target $e_i$, `rank_optimum` takes unit scale wherever $|z_j|\ge|z_i|$ and zero elsewhere. It gives a zero-penalty dual solution and proves its squared coefficient error minimal among all vectors $s_j^2x_j'u$ with squared scales ordered by the absolute scores, even with unrestricted $u$. It includes tied scores. This theorem takes $i$ as input. Identifying the target from Gaussian data and the distinction between this cutoff and the unknown-support rule of (6) are discussed in the manuscript.

The probability limits, Gaussian calculations, general fixed sparse targets, sample size regimes, empirical cutoff in (6), pure powers and conclusions about optimal leading and additive constants are mathematical arguments in prose. No formal statistical limit theorem is claimed. Human technical review and priority remain pending.
