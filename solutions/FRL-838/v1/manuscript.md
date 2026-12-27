# Weak observability in scalar Gaussian identification

This draft isolates a minimax obstruction for estimating the transition pole and for selecting the realization order. It compares the obstruction with the singular value of the prediction Hankel matrix. The model has known nondegenerate process and observation noises, a fixed stability margin, and scalar observations.

## A two-point experiment

Let $x_0=0$, $x_{t+1}=a x_t+\sqrt{s}\,u_t+w_t$, and $y_t=\sqrt{s}\,x_t+v_t$, with independent standard Gaussian noises and independent standard Gaussian observed inputs. Take $0<s\le1$ and $|a|,|b|\le1/2$. Both input-output systems are minimal. Let $L_a$ be the strictly lower triangular $T$-by-$T$ matrix whose entry at lag $j\ge1$ is $a^{j-1}$. Conditional on the input vector, the observation vector has mean $s L_a u$ and covariance $\Sigma_a=I+s L_a L_a^\top$.

For every $T$ one has
\[
 \|L_a\|_{\rm op}\le2,\quad
 \|L_a-L_b\|_{\rm op}\le4|a-b|,\quad
 \|L_a-L_b\|_{\rm F}\le4\sqrt T |a-b|.
\]
Expand the triangular matrices in powers of the shift and use the telescoping formula for $a^j-b^j$. Hence
\[
 \|\Sigma_a-\Sigma_b\|_{\rm F}\le16s\sqrt T|a-b|.
\]
For positive definite covariances bounded below by the identity, the covariance part of their Gaussian KL divergence is at most one fourth of the squared Frobenius difference. This follows by integrating the second derivative of minus log determinant along the line segment between the covariances. The mean part contributes at most $8Ts^2|a-b|^2$ in expectation over $u$. Thus the joint KL divergence is at most $72Ts^2|a-b|^2$.

For $0<\varepsilon\le1/4$, compare poles $a=-2\varepsilon$ and $b=2\varepsilon$. An estimate within $\varepsilon$ with probability at least $1-\delta$ under both models induces a binary test. For $\delta\le1/4$, its relative entropy is bounded below by a positive absolute constant times $\log(1/\delta)$. Therefore the number of observations is at least of order $\log(1/\delta)/(s^2\varepsilon^2)$. Similarity preserves the scalar pole. This claim is about parameter accuracy. Absolute transfer-function accuracy can become easier when $s$ is small.

For comparison to order selection, use the order-zero model with identical observed inputs and independent standard Gaussian outputs. The same KL calculation with zero mean and identity covariance at the null costs at most $C T s^2$. Thus distinguishing order zero from a minimal order-one system costs order $s^{-2}\log(1/\delta)$ even when the alternative pole is fixed and known.

The ordinary input Hankel has rank one and singular value $s$ times the product of the Euclidean norms of two geometric vectors of ratio $a$. These norms each lie between one and $2/\sqrt3$ for any positive finite block length. For the prediction Hankel, let $P$ be the stationary prediction variance, with $1\le P\le4/3$. The Kalman gain is $K=aP\sqrt{s}/(1+sP)$ and the prediction transition is $a-K\sqrt{s}=a/(1+sP)$. The corresponding Hankel uses the two input coefficients $C[K,B]=[aPs/(1+sP),s]$ and geometric vectors of ratio $a/(1+sP)$. Its rank-one singular value is the product of the coefficient vector norm and the two geometric vector norms. This places it between $s$ and $4\sqrt{13}s/9$, uniformly for positive block lengths. The inverse-square scale is unavoidable uniformly over this family even for likelihood methods with correctly specified process noise.

## A direct upper bound with matching dependence

The two earliest cross moments suffice. Under an independent standard Gaussian input design, $E[y_{t+1}u_t]=s$ and $E[y_{t+2}u_t]=sa$. If $s$ is known, estimating only the second moment gives an estimate of $a$. The statistic over $T-2$ observations is a quadratic form in the joint Gaussian input and independent process and observation noises. Its symmetric matrix has operator norm bounded by an absolute constant divided by $T-2$, and Frobenius norm bounded by an absolute constant divided by $\sqrt{T-2}$. The reason is that the input and noise-to-observation maps are compositions of shifts and the geometrically summable filters above, whose operator norms are uniformly bounded. Gaussian quadratic-form concentration gives simultaneous cross-moment error at most $C(\sqrt{\log(1/\delta)/T}+\log(1/\delta)/T)$. The ratio of the two estimates handles unknown $s$, using a default zero if the sample denominator is zero and clipping the ratio to the stability interval. When the error bound is at most $s/2$, the ratio error is at most three times the moment error divided by $s$. Thus the lower rate is attained in this scalar class without choosing a past horizon.

This is a scalar boundary for the general question. It leaves intrinsic-dimension guarantees for larger systems and finite-sample comparisons of weighted subspace algorithms to subsequent work.

## Order testing with both models of positive order

The same obstruction holds between orders one and two. In both models add a common independent state with pole zero, input coefficient one, process variance one and observation coefficient one. In the order-two model retain the weak state above at a fixed pole $a=1/2$. In the order-one model omit that state. There is one shared observed input. The contribution of the common state to conditional observation covariance is positive semidefinite, so both models still have covariance bounded below by the identity. Their conditional mean difference is $sL_{1/2}u$ and their covariance difference is $sL_{1/2}L_{1/2}^{\top}$. The same relative entropy calculation is at most $6Ts^2$. The binary testing argument applies unchanged. In the order-two model the controllability and observability matrices of order two have nonzero determinants because both coordinates have nonzero input and observation coefficients and the poles differ.

For the ordinary input Hankel with block sizes at least two, the common state contributes a matrix supported on its top-left entry, with entry one. The weak state contributes $s$ times the outer product of geometric vectors. The rank-two matrix has operator norm at most $1+4s/3$. Its top-left two-by-two minor has determinant $s/4$. The product of the two nonzero singular values is at least the absolute determinant of this minor. This follows by applying the exterior square of the Hankel map to the first two coordinate vectors. Therefore the smaller nonzero singular value is bounded below by $s/[4(1+4s/3)]$, and above by $4s/3$ by comparison with the rank-one common contribution. This last comparison is for the ordinary input Hankel and does not require a Riccati calculation for the two-state model.

## Prior work and scope

The positive-order example should be read alongside Sarkar, Rakhlin and Dahleh's Gaussian order-testing construction in Appendix 15. Their argument already links a small second Hankel singular value to the difficulty of distinguishing orders one and two. Here the two noise variances are fixed at one, and the separate scalar family relates additive pole accuracy to the prediction Hankel. The results concern fixed-horizon Gaussian inputs. They leave general dimension dependence and comparisons among MOESP, N4SID and Ho–Kalman open. [Sarkar, Rakhlin and Dahleh, Appendix 15](https://www.jmlr.org/papers/volume22/19-725/19-725.pdf#page=60)
