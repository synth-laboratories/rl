# FRL-834 · The statistical cost of the points an algorithm queries

Ge, Jain, Kakade, Kidambi, Nagaraj and Netrapalli ask whether an algorithm can keep its actual queries as accurate as a separately reported estimate. Their non-adaptive rule uses predetermined scalar coefficients on earlier stochastic gradients. The manuscript gives matching orders for quadratic models and records when a nonsmooth algorithm can avoid the logarithmic loss. [Pinned paper, §2.2](https://proceedings.mlr.press/v99/ge19b/ge19b.pdf#page=3)

## Quadratics with a positive curvature floor

In fixed dimension, the optimal asymptotic query penalty for least squares grows as $\sqrt\kappa$ relative to the separate-output minimax benchmark $d\sigma^2/(2t)$. For streaming regression the class has a uniform covariate fourth-moment bound $\mathbb E[\|X\|^2XX^\top]\preceq R^2H$, and $\kappa=\min(L,R^2/d)/\mu$. This ratio uses the largest attainable mean eigenvalue and the common curvature floor. It can differ from the condition number of an individual Hessian. For the additive model, $\kappa=L/\mu$.

A fixed data law forces the lower bound infinitely often, even for time-dependent matrix coefficients, offsets and a random precommitment independent of the data. The penalty is strictly above one for each $\kappa>1$. A scalar harmonic rule attains one at $\kappa=1$. For $\kappa>1$ a two-state scalar rule has leading penalty at most
$$
\frac{\sqrt\kappa}{2}+\frac{\kappa^{1/4}}2+\frac14 .
$$
Its proof controls every allowed spectrum and accounts for the multiplicative noise in streaming regression.

For squared gradient norm on quadratics, the separate-output benchmark is $\sigma^2/t$ under the total centered-variance bound. The condition-number order is again $\sqrt\kappa$ in fixed dimension. The displayed upper constant applies when the oracle admits a fixed covariance envelope of trace at most $\sigma^2$. Under the full conditional variance assumption the same rule gives the displayed upper multiplied by $d$. The expected gradient norm has penalty of order $\kappa^{1/4}$ for deterministic affine rules.

## Quadratics without a curvature floor

The optimal uniform anytime orders at actual queries are $t^{-2/3}$ for excess risk and $t^{-4/5}$ for squared gradient norm. Dyadic batched extrapolation attains these rates, counting each repeated oracle call. The lower bounds compare cumulative expected loss across the first $N$ queries and allow coefficients designed for that horizon. They imply the impossibility of a faster uniform anytime rate. A distinct result shows that one fixed law forces an unbounded ratio to the separate-output benchmark. The proof of the exact polynomial order can use a different law for each horizon.

## The exact leading constant

For positive floors, the manuscript identifies the sharp constant for scalar arrays with an extremal problem over weighted planar domains. The mixture of admissible Hessian spectra defines the density. The critical mass is the mass at which a region containing the logarithmic source first reaches a specified point. A finite determinant inequality proves the query lower bound, and stable rational filters realize constants arbitrarily close to the variational value. With rational class parameters, enumerable certificates give converging lower and upper brackets. The formula also covers full matrix arrays when every spectral tuple is admissible. It assumes a fixed covariance envelope in the squared-gradient model.

## Nonsmooth objectives

Known anytime online-to-batch rules query their averages and remove the logarithmic penalty under bounded trajectory second moments. The manuscript gives the deterministic scalar formulas and verifies the moment condition for a quadratic regularizer plus a Lipschitz convex function. A bound on centered oracle variance and a radius alone allow unbounded nonsmooth minimax loss.

## Evidence

The [manuscript](manuscript.md) proves the stochastic, asymptotic and variational results. The [scope audit](review/scope.md) maps 60 checked Lean declarations to the finite rational-grid obstruction on actual scalar queries and to algebraic steps in the other arguments. The [worked exercise](exercise.md) uses actual one-dimensional gradients and Boolean noise to prove the finite obstruction. The [literature review](review/literature.md) compares the results with Petkov’s additive-noise analysis and earlier work. Human technical review is pending. Priority remains unestablished.
