# What the certificate proves

**Yes.** [FRL-276, revision 1](../../../../questions/FRL-276/v1/) asks whether the row-sensitive error of a truncated shifted successor measure can be controlled by visitation ratios along possible transitions. The [manuscript](../manuscript.md) proves this for the stipulated chain and sampling model with universal constants $c=1/8192$ and $C=1024$. The accompanying Lean certificate verifies the finite probability, matrix and perturbation arguments described below, including a conditional high-probability reduction. Human technical review is pending.

## Statement and correspondence

Use the question's $L_{\rm edge}$, weighted adjoint and population gap $\Delta=\sigma_r-\sigma_{r+1}$. Set

$$
H=(1-\gamma)^{-1},\qquad T=\max\{k,H\},\qquad
\eta=\sqrt{L_{\rm edge}\log((k+2)rn/\delta)},\qquad e=HT\eta.
$$

Write $W=\max(\|M\|_{2,\infty},\|M^\dagger\|_{2,\infty})$. If $8192e\le\min(1,\Delta)$, then with probability at least $1-\delta$,

$$
\|[\widehat M]_r-[M]_r\|_{2,\infty}
\le \frac{1024We}{\Delta}.
$$

Stationarity implies contraction on $L^2(\nu)$, and constants witness $\sigma_1(M)=H$. Thus $\Delta\le\sigma_r\le H\le T$, $e\le T^2\eta=\Gamma_\delta$, and $W/\Delta\le C_r$. The bound implies the frozen question with the same constants. The local ratios govern the sampling factor, while $W$ and the singular gap still depend on the population chain. A positive outer singular gap persists on the good event, so the empirical tie rule has no effect there.

- [Conditional sampling](../lean/Solution.lean#L26-L871) and [row sampling](../lean/Solution.lean#L872-L1368). The certificate verifies the finite product identities for the original destinations and the auxiliary Bernoulli and companion variables. It checks the exact row and column residual actions, their weighted adjoints and their conditional moment bounds. The weighted row recovery uses the weight of that particular coordinate.
- [Concentration ingredients](../lean/Solution.lean#L1369-L1680) and [finite union](../lean/Solution.lean#L3026-L3448). The certificate checks finite weighted Gram identities, variance bounds, the scalar Bernstein exponent calculation and the simultaneous probability estimate from the stipulated individual tail inequalities.
- [Clipping](../lean/Solution.lean#L1681-L1989) and [transfer](../lean/Solution.lean#L3450-L3624). Checking the radius at each distinct positive row length suffices for every radius, including the radius chosen using the empirical singular frames. The certificate verifies nonexpansiveness of weighted clipping, its transfer through a common isometry and the resulting row estimate.
- [Shifted resolvents](../lean/Solution.lean#L1990-L2352) and [spectral geometry](../lean/Solution.lean#L2353-L3024). The certificate checks the order-sensitive perturbation identity, power and resolvent estimates, Frobenius and spectral complement inequalities in eigenbasis coordinates, the projector difference bound and paired-frame alignment. In the application the two spectral complements give $\|\widehat\Pi-\Pi\|\le448e/\Delta$ for the leading right singular projections. The aligned left and right frames use the same orthogonal change of basis.
- [Final estimate](../lean/Solution.lean#L3625-L3819) and [high-probability reduction](../lean/Solution.lean#L3820-L3895). The certificate checks both absorptions, the constants in the truncation estimate and passage to original observations. Its final proposition gives the two row-action bounds from explicit finite-event and stability premises. It then converts the stronger bound to the rate asked in the question.

## Review limits

The written proof supplies the probabilistic model linking the finite arrays and events to the original independent row samples. It applies matrix and scalar Bernstein, including their conditional forms and the second-moment comparison for conditional expectation. It also identifies the weighted coordinates with the ordinary Euclidean matrix operators, establishes the contraction and top singular value, invokes existence of the weighted singular decompositions, Weyl's inequality and the requisite spectral bases, and supplies the concrete interpretations of the comparison, truncation and singular-action hypotheses. These bridges and the corridor example in Section 8 are written mathematics. In particular, [the final Lean proposition](../lean/Solution.lean#L3850-L3877) takes the individual tail inequalities, the augmented-law marginal and the existence of the stability data on the good event as explicit premises.

The bound concerns supplied positive invariant weights, fixed independent row counts, shift $k\ge0$, rank $1\le r<n$ and a positive population gap in the stated small-error regime. It covers nonreversible and reducible chains with such weights, as well as repeated singular values within the leading block. Estimation with unknown weights, trajectory-dependent samples and extensions to the full state-action problem of the source paper remain outside its scope. [The source direction](https://arxiv.org/pdf/2509.05193v3#page=25) is addressed here in the single-action specialization fixed by the question.

The [33 target comparisons and axiom reports](../lean/Solution.lean#L4222-L4287) are present in the archived certificate. A separate model session reconstructed the 189,046-byte source from 32 components and reproduced every axiom report byte for byte with the pinned compiler and shared prebuilt dependencies. It did not rebuild those dependencies. Priority remains unconfirmed.
