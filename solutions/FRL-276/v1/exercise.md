# Removing column noise from transition samples

A categorical observation contributes to exactly one column of a transition matrix. This exercise shows how to isolate the noise in a column while respecting that dependence. It also shows why finitely many clipping radii suffice for the local error estimate in FRL-276, motivated by [Appendix C.1 of the shifted successor-measure paper](https://arxiv.org/pdf/2509.05193v3#page=25).

Let $P$ be a row-stochastic matrix with positive invariant probability $\nu$. Row $x$ has $Z_x$ independent samples. Write $D_\nu=\operatorname{diag}(\nu)$ and use the weighted adjoint $A^\dagger=D_\nu^{-1}A^\top D_\nu$. For an array $F$ with Euclidean rows $F_x$, use

$$
\|F\|_{\rm HS}^2=\sum_x\nu_x\|F_x\|_2^2.
$$

## Questions

1. Take one observation from a row with probabilities $(1/2,1/3,1/6)$. Let $B$ indicate a visit to the first destination. Set the first entry of the observed one-hot row to zero. What is the conditional probability that $B=1$ when the remaining entries are $(0,0)$? What happens to this information if the row contains many observations and we retain all the other counts?

2. For a general destination $j$, write $p=P_{xj}$ and suppose $0<p<1$. Draw $B\sim\operatorname{Bernoulli}(p)$ and an independent alternative destination $Y$ with probabilities $P_{xy}/(1-p)$ over $y\ne j$. The observed destination is $j$ when $B=1$ and $Y$ otherwise. Find the conditional mean of the one-hot row given $Y$. Subtract this mean from the observation. In particular, what is the $j$-th entry of that difference?

3. Let $L=L_{\rm edge}$ be the maximum of $(\nu_x+\nu_y)/(Z_x\nu_y)$ over supported transitions. Fix $F$ given the retained alternatives for $j$, with each row of norm at most one. One sample contributes the fluctuation

   $$
   S=\frac{B-p}{Z_x}e_x(e_j-e_Y)^\top.
   $$

   Show that $\|S^\dagger F\|_{\rm HS}^2$ is at most $2L(B-p)^2\nu_x/Z_x$. Then sum its conditional second moments over all the samples and rows. Which identity for $\nu$ turns this into a bound involving only $\nu_j$?

4. For $b>0$ let $G_b=\operatorname{clip}_b(F)/b$, where clipping scales each row to length at most $b$. Suppose the nonzero row lengths of $F$ are $1,2,4$. Express $G_3$ as a convex combination of $G_2$ and $G_4$. More generally, let $u\ge0$ and suppose $\|EG_b\|_{\rm HS}\le u$ for each distinct positive row length $b$, where $E$ is a linear matrix operator. Show that this implies the same bound for every $b>0$.

## Answer key

1. The conditional probability is one. A visit to the first destination is exactly the case in which the other two indicators vanish. With a fixed total of $Z_x$ observations, the removed count is $Z_x$ minus the sum of the retained counts. This rules out treating the removed column and the retained entries as independent.

2. Averaging over $B$ gives the retained row $p e_j^\top+(1-p)e_Y^\top$. Its fluctuation is $(B-p)(e_j-e_Y)^\top$. The $j$-th entry is $B-p$, exactly the estimation noise at destination $j$. The alternative draw may also be constructed from the original observation by keeping it as $Y$ whenever it misses $j$ and drawing a fresh alternative whenever it hits $j$. Conditional on the alternative draws for this destination, the indicators remain independent across observations. For $p=0$ retain the original observation. For $p=1$ the observation is deterministically $j$. The fluctuation is zero in both cases.

3. Weighted adjunction places the row $F_x$ in the two output rows $j$ and $Y$, with respective coefficients $(B-p)\nu_x/(Z_x\nu_j)$ and $-(B-p)\nu_x/(Z_x\nu_Y)$. Therefore

   $$
   \|S^\dagger F\|_{\rm HS}^2
   \le (B-p)^2\frac{\nu_x^2}{Z_x^2}\left(\frac1{\nu_j}+\frac1{\nu_Y}\right)
   \le 2L(B-p)^2\frac{\nu_x}{Z_x}.
   $$

   The last inequality uses the support of both transitions $x\to j$ and $x\to Y$. Conditional on all the retained alternatives for $j$, the variance of $B$ remains $p(1-p)\le p$. Summing over $Z_x$ samples per row gives

   $$
   \sum_{x,h}\mathbb E\bigl[\|S_{x,h}^\dagger F\|_{\rm HS}^2\mid\text{retained alternatives for }j\bigr]
   \le 2L\sum_x\nu_xP_{xj}=2L\nu_j.
   $$

   Here $F$ can be any array of maximum row length one determined by those alternatives. The last step uses stationarity. A Hilbert–Schmidt concentration bound thus carries a factor $\sqrt{\nu_j}$. Extracting the $j$-th row costs at most $1/\sqrt{\nu_j}$, allowing those factors to cancel.

4. Each normalized row is $F_x/\max(b,\|F_x\|_2)$. Between consecutive positive row lengths the identity of the clipped rows is fixed, so $G_b$ is affine in $1/b$. Since $1/3=(1/3)(1/2)+(2/3)(1/4)$, we have

   $$
   G_3=\tfrac13G_2+\tfrac23G_4.
   $$

   The same argument on every interval and convexity of the Hilbert–Schmidt norm bound $\|EG_b\|_{\rm HS}$ by the larger endpoint norm. Below the smallest positive row length the normalized array is constant. Above the largest row length $s$, it equals $(s/b)G_s$. The zero array is immediate. This leaves at most one endpoint test per row. Consequently a bound established at all positive row lengths holds simultaneously at every radius, even at a radius selected after observing the fluctuations. Multiplying by $b$ gives $\|E\operatorname{clip}_b(F)\|_{\rm HS}\le ub$, which also holds at $b=0$.

These two devices work together in the [proof](manuscript.md). Conditional column centering supplies the correct local variance, and clipping transfers it to arrays built from empirical singular vectors at a data-dependent scale.
