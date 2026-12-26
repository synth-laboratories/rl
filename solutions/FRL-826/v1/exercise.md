# Exercises on group-relative policy optimization

## 1. What centering a finite group costs

Let \((R_i,Z_i)\) for \(1\le i\le G\) be iid real pairs with finite fourth moments, each centered, and let \(c=\mathbb E[RZ]\). Define
\[
U_G=\frac{1}{G-1}\sum_{i=1}^G(R_i-\bar R)Z_i.
\]
Derive its mean and variance for every \(G\ge2\). If \(Z=wS\) for a likelihood ratio \(w=P/Q\) and a target score \(S=\partial_\theta\log P\), explain why the formula applies to a reward with any mean and gives an unbiased target gradient.

## 2. What the length-geometric weight does

Take \(T\) iid Bernoulli tokens, with success probability \(1/3\) under the sampling policy and \(2/3\) at the target. Let \(X\) be the empirical success fraction. Work with the logit parameter and the score divided by \(T\).

1. Show that the squared likelihood ratio tilts the sampling law to a Bernoulli product law with success probability \(8/9\), with total mass \((3/2)^T\).
2. Find the geometric-weighted feature as a function of \(X\) and show that it has positive derivative at \(X=1/3\).
3. On lengths divisible by three, pay reward one on \(X\le1/3\) or \(X\ge2/3\), and zero elsewhere. Explain how the exact estimator can point up while the expected geometric-weighted update points down for large \(T\).

## 3. When a fixed clip can stop learning

A behavior policy has success probability \(1/2\) on a binary decision. At target probability \(3/4\), use the signed clipped minimum with clip widths \(1/5\). The reward on success is one and on failure zero. Compute both importance ratios. Explain why every finite-group sample update vanishes under this fixed behavior. What happens to the direction when the behavior is refreshed to \(3/4\)?

## Answer key

### 1. Finite-group covariance

Expand the numerator to obtain
\[
U_G=\frac1G\sum_i R_iZ_i-\frac{1}{G(G-1)}\sum_{i\ne j}R_iZ_j.
\]
The diagonal terms have mean \(c\) and the off-diagonal terms have mean zero. Each cross term between the two sums contains a centered variable at an unpaired index. Among products in the off-diagonal sum, the identical pair contributes \(\mathbb E[R^2]\mathbb E[Z^2]\) and the reversed pair contributes \(c^2\). All other products likewise have a centered variable at an unpaired index. Thus
\[
\operatorname{Var}(U_G)=\frac{\mathbb E[R^2Z^2]-c^2}{G}
+\frac{\mathbb E[R^2]\mathbb E[Z^2]+c^2}{G(G-1)}.
\]
Adding constants to the observed reward or feature leaves the estimator unchanged. The likelihood ratio gives \(\mathbb E_Q[wS]=\mathbb E_P[S]=0\), and the score identity gives \(\mathbb E_Q[RwS]=\partial_\theta\mathbb E_P R\) for a fixed verifier. Both identities hold on the common support under differentiation of the finite target law.

### 2. Bias and variance of the two weights

For one success, the unnormalized squared-weight mass is \((1/3)2^2=4/3\). For failure it is \((2/3)(1/2)^2=1/6\). These sum to \(3/2\), and normalizing gives masses \(8/9\) and \(1/9\). Products give the stated total mass and tilted law.

The geometric feature is \(F(X)=2^{2X-1}(X-2/3)\). Its derivative at \(1/3\) is \(2^{-1/3}(1-\log(4)/3)>0\). Under the target the score is positive on the upper rewarded tail with expectation of order \(T^{-1/2}\), by the binomial central limit theorem and bounded standardized second moments. The lower rewarded tail has exponentially small probability. With the sampling law, the upper rewarded tail is exponentially unlikely. On its usual \(T^{-1/2}\) fluctuation scale about \(1/3\), the geometric feature is an increasing affine function to first order, while the reward is one on the lower half of those fluctuations. In detail, \(\sqrt T(X-1/3)\) tends to a centered nondegenerate Gaussian \(V\). Linearizing \(F\) gives a limiting scaled covariance of \(F'(1/3)\mathbb E[V\mathbf1_{\{V\le0\}}]<0\). Bounded derivative and the binomial second-moment bound justify passing to the mean. Group centering gives exactly this population covariance on average by Exercise 1.

### 3. Stale clipping

The ratios are \(3/2\) on success and \(1/2\) on failure. In any mixed group, success has positive standardized advantage and failure has negative advantage. The positive term is on the plateau above \(6/5\) and the negative term on the plateau below \(4/5\), so both derivatives are zero. Constant groups have zero standardized advantages. At refresh both ratios equal one and are strictly inside the clip. A mixed group then gives a strictly positive success-logit update, and such a group has positive probability for each \(G\ge2\). The two behaviors therefore give different expected directions at the same target policy.

See the [manuscript](manuscript.md) for the vector variance identity, the fixed off-policy estimation bound and the global convergence hypotheses.
