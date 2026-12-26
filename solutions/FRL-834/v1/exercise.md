# Exercise · A finite family that forces costly queries

## Setup

Fix positive integers $m,p$, and a number of calls $N\ge m(4m^2)^p$. An arbitrary deterministic scalar array $A_{tj}$ chooses
$$
w_t=\sum_{0\le j<t}A_{tj}\big(r(w_j-x)+\xi_j\big),\qquad 0\le t<N.
$$
The first query is zero. In the top-gain experiment $r=1$, $x=0$, and $(\xi_0,\ldots,\xi_{N-1})$ is uniformly distributed on the Boolean sign cube. Its cost is $E=\sum_t\mathbb E w_t^2$. The other experiments use $x=1$, zero noise and gains
$$
r_j=1-q_j,\qquad q_j=1-\frac{(j+1/2)^2}{m^2},\qquad 0\le j<m .
$$
Their costs are $L_j=r_j^p\sum_t(w_t-1)^2$.

For $p=1$ the costs are twice the usual least-squares excess loss. For $p=2$ they are squared gradient norms. Each noiseless experiment comes from $X=\sqrt{r_j}$, $Y=X$. In the top-gain experiment use $X=1$, $Y=-\xi$, with fresh independent signs. All these laws satisfy the same unit parameter bounds. [Manuscript, §§3–5](manuscript.md)

## Questions

1. Derive a single strictly triangular matrix $T$ that represents the noise response at the top gain and the bias response at all the other gains. Compute the costs from this matrix.
2. Use $F(z)=\prod_j z/(1-q_jz)$ and row-energy damping to show that $E\le m/16$ implies $\|F(T)\|_{\rm op}\le F(1)/2$.
3. Bound the residues of the rational test and combine the two cases to prove that some experiment has cost strictly greater than $m/81$. What order follows when $m$ grows as a power of $N$?

## Answer key

**1. One response for all the gains.** Treat $A$ as strictly triangular on the $N$ time indices. Put $T=I-(I-A)^{-1}$, $R_q=T(I-qT)^{-1}$, and $b_q=\mathbf1-(1-q)R_q\mathbf1$. Substituting $r=1-q$ in the update and moving the unit-gain term to the left gives $w=R_q((1-q)x\mathbf1-\xi)$. At the top gain $w=-T\xi$. The sign cube has identity covariance: a sign squares to one, and flipping one sign cancels its product with another. Therefore $E=\|T\|_F^2$. On the noiseless grid $w-\mathbf1=-b_{q_j}$, so $L_j=(1-q_j)^p\|b_{q_j}\|^2$. Lean’s `Queries.query_response`, `Queries.fair_moments` and query-loss identities certify these substitutions.

**2. Low noise suppresses the rational test.** Write $E_t=\sum_{i\le t}\sum_{j<i}T_{ij}^2$ with $E_{-1}=0$. Use the diagonal $D_{tt}=\exp(-2E_t)$. Row Cauchy–Schwarz and
$$
e^{-4E_t}(E_t-E_{t-1})\le \tfrac14(e^{-4E_{t-1}}-e^{-4E_t})
$$
give $\|DTD^{-1}\|_{\rm op}\le1/2$ by telescoping over $t>j$ for each input column $j$. Monotonicity gives $\|DTD^{-1}\|_F\le\sqrt E$. The Taylor coefficients of $F$ are nonnegative and the series starts at degree $m$, since $0\le q_j<1$. Applying the bounds to each power of the nilpotent matrix gives $\|DF(T)D^{-1}\|_F\le2\sqrt E F(1/2)$. Also $F(1/2)\le 2^{-m}F(1)$. Hence
$$
\|F(T)\|_{\rm op}\le 2\sqrt E\,e^{2E}2^{-m}F(1).
$$
If $16E\le m$, then $4\sqrt E\le\sqrt m\le(3/2)^m$ and $e^{2E}\le(4/3)^m$. These inequalities give the claimed factor $1/2$, including $m=1$. Lean’s `Queries.rational_damping` and `Queries.grid_threshold` implement the estimates.

**3. The grid forces bias when noise is cheap.** The partial fractions in the variable $1/z$ give $F(T)=\sum_j c_jR_{q_j}$ with $c_j=\prod_{i\ne j}(q_j-q_i)^{-1}$. Thus
$$
F(1)\mathbf1=F(T)\mathbf1+\sum_j\frac{c_j}{1-q_j}b_{q_j}.
$$
Put $P=\prod_{i=0}^{m-1}(i+1/2)^2$, $D_j=(m-1-j)!(m+j)!$. Factoring $(i+1/2)^2-(j+1/2)^2=(i-j)(i+j+1)$ in the product shows
$$
\frac{|c_j|}{(1-q_j)F(1)}=\frac{4P}{(2j+1)D_j}\le\frac2{2j+1}.
$$
Indeed $D_j\ge D_0=(m!)^2/m$, while $(2m+1)P\le(m!)^2$ by induction. In the induction, the ratio of the normalized products at $m+1$ and $m$ is $1-1/[4(m+1)^2]$. The last two inequalities give $D_j\ge2P$.

If $E\le m/16$, the identity and the operator bound give $\sqrt N\le4\sum_j v_j\|b_{q_j}\|$, where $v_j=(2j+1)^{-1}$. Since $\sum_j v_j^2\le 2$, Cauchy–Schwarz gives $N\le32\sum_j\|b_{q_j}\|^2$. For $p\ge1$,
$$
 (4m^2)^p v_j^2 (1-q_j)^p=(2j+1)^{2p-2}\ge1.
$$
Using the horizon inequality, the bias case gives $m\le32\sum_j v_j^2L_j$. In the other case $m<16E$. Either way $m\le16E+32\sum_jv_j^2L_j$. If all costs were at most $m/81$, the right side would be at most $80m/81$, a contradiction. The pathwise last inequality also averages over a seed without choosing gains based on that seed. Lean’s `Queries.hard_queries` gives the stated strict bound for a deterministic array with the full Boolean noise law. Its companion `Queries.query_minimax` handles finite seed mixtures with the specified noise moments.

Choosing $m$ of order $N^{1/(2p+1)}$ forces cumulative cost of that order, consistent with the uniform rates $t^{-2/3}$ at $p=1$ and $t^{-4/5}$ at $p=2$. The manuscript uses Chebyshev nodes for its separate continuum argument and for its finite-horizon proof. The half-integer-square grid here gives explicit factorial spacing for the theorem checked in Lean.
