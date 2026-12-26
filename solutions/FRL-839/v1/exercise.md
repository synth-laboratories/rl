# Exercise · Paying for residual information

Suppose a fully observed LQR experiment uses normalized state columns $z_t\in\mathbb R^d$ and physical input deviations $h_t\in\mathbb R^m$, with $h_t$ chosen before the next observation. Fix a positive definite ridge matrix $A_0$ and a scale $e>0$. Let
$$
A_t=A_0+\sum_{i<t}z_i z_i^\top,\qquad
C_t=\sum_{i<t}h_i z_i^\top,\qquad
L_t=C_t A_t^{-1}.
$$
Define $d_t=1+z_t^\top A_t^{-1}z_t$ and $b_t=(h_t-L_tz_t)/\sqrt{e d_t}$.

1. Show that $e\sum_{t<n}b_t b_t^\top$ equals the regularized residual Gram. Derive its connection to the predictive observation when an unknown Gaussian linear nuisance is integrated out.
2. Let $S\succ0$ be the normalized input information in the $H$ metric. Suppose an error matrix $V$ has centered uncorrelated rows with covariance $(eS)^{-1}$, and $a^2\|C\|_F^2=e$ for a fixed nonzero matrix $C$. Compute the risk of $aV^\top C+D$ for a deterministic offset $D$. What design minimizes excitation plus estimation risk?
3. In physical coordinates let $H=\operatorname{diag}(1,9)$. How much larger is the best physically isotropic leading cost?

## Answer key

**1. The finite residual account.** Write $\Gamma_t=\sum_{i<t}h_i h_i^\top-C_t A_t^{-1}C_t^\top$. Completing the square in any fit $L$ gives
$$
\sum_{i<t}(h_i-Lz_i)(h_i-Lz_i)^\top+LA_0L^\top
=\Gamma_t+(L-L_t)A_t(L-L_t)^\top .
$$
For the next sample put $p=A_t^{-1}z_t$ and $s=h_t-L_tz_t$. Direct multiplication gives the new normal equations at $L_{t+1}=L_t+s p^\top/d_t$. Substituting this into the new completed square yields
$$
\Gamma_{t+1}-\Gamma_t=ss^\top/d_t=e b_t b_t^\top .
$$
Sum from $\Gamma_0=0$. This holds for every data path. Lean’s `AdaptiveControl.residual_step` gives the update and `AdaptiveControl.residual_information` telescopes it.

For the prediction, consider whitened observations $y_t=N z_t+\delta M h_t+\xi_t$, with independent standard normal noise, independent centered Gaussian rows of $N$ with precision $A_0$, and fixed $M$. Given the history and a fixed $M$, the posterior nuisance mean is the ridge fit of $y_i-\delta M h_i$ on $z_i$. Let $\widehat L_t^y$ be the ridge fit of $y_i$ alone. Linearity makes the predictive mean $\widehat L_t^y z_t+\delta M(h_t-L_t z_t)$, and the predictive covariance is $d_t I$. Thus returning the rescaled measurement $(y_t-\widehat L_t^y z_t)/\sqrt{d_t}$ gives conditional mean $\delta\sqrt e\,M b_t$ and identity covariance. The next $b_t$ uses the incoming state and action and needs no future observation. Lean’s `AdaptiveControl.query_law_and_cost` checks the simultaneous algebraic reconstruction and cost identities. The conditioning and Gaussian probability laws are established in manuscript §10.

**2. The balanced experiment.** The offset cross term has expectation zero. For a row covariance $(eS)^{-1}$, direct contraction gives $\mathbb E[VV^\top]=\operatorname{tr}((eS)^{-1})I$. The risk is therefore $\|D\|_F^2+\operatorname{tr}S^{-1}$. Adding $\operatorname{tr}S$ for excitation gives the exact remainder
$$
\operatorname{tr}S+\mathbb E\|aV^\top C+D\|_F^2-2m
=\|D\|_F^2+\operatorname{tr}\big[(S-I)S^{-1}(S-I)\big].
$$
The minimum is $2m$, attained exactly at $D=0$ and $S=I$. For a finite witness with $S=I$ and $e=1$, take $V=\pm\sqrt{dm}\,e_i e_j^\top$ uniformly over $2dm$ atoms. The signs center the law and each entry has variance one, with distinct entries uncorrelated. This is the finite second-moment version in `AdaptiveControl.sharp_moment_cost` and `AdaptiveControl.moment_attainment`. The manuscript uses the corresponding conditional moments of a Gaussian posterior and proves the asymptotic comparison to the actual loss.

**3. Isotropy in the physical inputs.** Physical design $bI$ gives $S=bH$. The cost is $10b+(10/9)/b$, minimized at $b=1/3$ with value $20/3$. The unrestricted cost is $2m=4$, giving the factor $5/3$. The corresponding optimal physical design $H^{-1}=\operatorname{diag}(1,1/9)$ is anisotropic. Lean’s `AdaptiveControl.spherical_value` checks the scalar minimization, and `AdaptiveControl.spherical_equality` identifies when the same restriction has no cost.

[Full argument, §§3, 6 and 10](manuscript.md) · [Verification scope](review/scope.md)
