# Local sampling bounds for truncated successor representations

**Yes.** In the fixed-policy model of [FRL-276](../../../questions/FRL-276/v1/), the sampling penalty can depend only on the visitation ratios across possible transitions. We prove a slightly stronger estimate. The proof uses the empirical transition matrix throughout. Auxiliary samples in the argument cost the learner no observations.

## 1. Result

Fix a row-stochastic matrix $P$ on $n$ states with a supplied, strictly positive invariant probability $\nu$. From row $x$ draw $Z_x\ge 1$ independent destinations with law $P(x,\cdot)$. All counts are fixed and the draws from different rows are independent. Write $\widehat P$ for the row frequencies. For $0<\gamma<1$ and integer $k\ge0$ set

$$
R_X=(I-\gamma X)^{-1},\qquad A_i(X)=X^i R_X,\qquad
M=A_k(P),\qquad \widehat M=A_k(\widehat P).
$$

Thus $Mf$ is the expected discounted sum of a reward function $f$, starting the sum after $k$ transitions and discounting from that time. All state spaces carry the norm of $\mathcal H=L^2(\nu)$. Write $\|\cdot\|$ for spectral norm and $\|\cdot\|_{2,\infty}$ for the norm from $\mathcal H$ to the maximum norm. The adjoint is $X^\dagger=D_\nu^{-1}X^\top D_\nu$ for $D_\nu=\operatorname{diag}(\nu)$. We use these same weights for every empirical operator.

Let $\sigma_1\ge\cdots\ge\sigma_n$ be the singular values of $M$. Choose $1\le r<n$ with $\sigma=\sigma_r$ and $\Delta=\sigma_r-\sigma_{r+1}>0$. Square brackets with subscript $r$ denote singular value truncation in $\mathcal H$, using any fixed rule for empirical ties. Define

$$
\begin{aligned}
H&=(1-\gamma)^{-1}, & T&=\max(k,H),\\
W&=\max\bigl(\|M\|_{2,\infty},\|M^\dagger\|_{2,\infty}\bigr),
& L&=\max_{x,y\,:\,P_{xy}>0}\frac{\nu_x+\nu_y}{Z_x\nu_y},\\
s&=(k+2)rn/\delta, & \eta&=\sqrt{L\log s},\qquad e=HT\eta.
\end{aligned}
$$

**Theorem.** For $0<\delta<1$, if $8192e\le\min(1,\Delta)$, then with probability at least $1-\delta$,

$$
\bigl\|[\widehat M]_r-[M]_r\bigr\|_{2,\infty}
\le 1024\,W\,\frac{HT\eta}{\Delta}. \tag{1}
$$

Jensen’s inequality and invariance give $\|P\|\le1$, and the constant unit vector is fixed. Hence $\sigma_1=H$ and $\Delta\le\sigma\le H\le T$. The archived hypothesis with $\Gamma_\delta=T^2\eta$ implies ours with the same small constant. Its requested error bound follows from (1) with $C_r=HW/(\sigma\Delta)$. No reversibility, irreducibility or exact rank assumption is needed.

The distinction between $W$ and $L$ matters. The population operator can itself have large rows. The claim concerns the extra sampling factor. Section 8 gives chains where $W$ stays bounded as the global visitation ratio grows exponentially.

## 2. Why a row and a column need different arguments

The empirical singular vectors depend on the transitions that we want to average against them. Replacing one row by its mean makes the missing observations independent of the resulting matrix. The adjoint presents a different problem. A row of the adjoint sees one **column** of the original matrix. Within each sampled row the column counts add to a fixed number. The remaining columns would reveal the entire missing count.

For each state $j$ we make two comparisons. In both, $Q$ denotes the matrix obtained by taking conditional expectations of individual observations given retained data, and $D=\widehat P-Q$.

* **Row comparison.** Retain all observations outside row $j$. Replace the whole row by $P(j,\cdot)$. The $j$-th row of $D$ agrees with that of $\widehat P-P$.
* **Column comparison.** For a sample in row $x$ let $p=P_{xj}$ and let $B$ indicate a hit on $j$. If the observation misses $j$, retain its actual destination $Y$. If it hits and $p<1$, retain a fresh $Y$ drawn from the row conditional on missing $j$. Thus $B$ and $Y$ are independent, and the original observation is $j$ on a hit and $Y$ otherwise. The retained contribution is the probability vector $p\,e_j+(1-p)e_Y$. For $p=1$ set the unused companion $Y=j$. For $p=0$ retain the observation. Both degenerate cases have zero residual. Consequently $Q_{xj}=P_{xj}$ and the $j$-th row of $D^\dagger$ agrees with that of $\widehat P^\dagger-P^\dagger$.

Here $e_y$ denotes a coordinate vector. Add the alternatives for all $j$ to the original product experiment, with fresh choices independent given the original observations. For a fixed comparison the retained data consist **only** of its own retained variables. In particular, conditional on the alternatives for one column, the indicators for that column are independent Bernoulli variables with their original parameters. We will add failure probabilities across the comparisons. This needs no independence between comparisons.

For arrays $F$ with $r$ columns write

$$
\|F\|_*=\max_x\|F(x,:)\|_2,\qquad
\|F\|_{\rm HS}^2=\sum_x\nu_x\|F(x,:)\|_2^2 .
$$

These arrays act from ordinary Euclidean space into $\mathcal H$. Let $\operatorname{clip}_b$ project each row onto the Euclidean ball of radius $b\ge0$ centered at zero.

## 3. One concentration event

For each of the $2n$ comparisons choose up to $2(k+1)$ arrays $F$ determined by its retained data. They need no common deterministic bound. The choices used in the proof are specified in Section 5. With probability greater than $1-\delta$ the following hold together.

1. For every comparison,
   $\|\widehat P-P\|,\|Q-P\|\le16\eta$, hence $\|D\|\le32\eta$.
2. $\|\widehat P^\dagger\mathbf1-\mathbf1\|_\infty\le16\eta$.
3. For each comparison at state $j$, each of its arrays, either $E=D$ or $E=D^\dagger$, and **every** $b\ge0$,

$$
\|E\operatorname{clip}_b(F)\|_{\rm HS}
\le16\eta\sqrt{\nu_j}\,b. \tag{2}
$$

We use [Tropp’s rectangular matrix Bernstein inequality, Theorem 1.6](https://arxiv.org/pdf/1004.4389v7#page=5). For independent mean-zero matrices of size $a\times b'$ with norms at most $R$ and both summed second-moment norms at most $v$, the probability that their sum has norm at least $t>0$ is at most

$$
(a+b')\exp\left(-\frac{t^2}{2(v+Rt/3)}\right).
$$

Larger positive bounds may always be substituted. After the normalizations below we can use $R=2L$, $v=4L$ and $t=16\eta$ in every case. Write $q$ for the resulting exponential factor.

### Transition and mass bounds

On every possible edge,

$$
1/Z_x\le L,\qquad \nu_x/(Z_x\nu_y)\le L,\qquad
\sqrt{\nu_x/\nu_y}/Z_x\le L. \tag{3}
$$

In Euclidean coordinates, obtained by conjugating with $D_\nu^{1/2}$, a single uncentered contribution from $x$ to $y$ is $S=Z_x^{-1}\sqrt{\nu_x/\nu_y}\,e_xe_y^\top$. Its norm is at most $L$. The left and right uncentered moment sums are diagonal with respective entries

$$
\frac{\nu_x}{Z_x}\sum_y\frac{P_{xy}}{\nu_y}\le L,\qquad
\frac1{\nu_y}\sum_x\frac{\nu_x}{Z_x}P_{xy}\le L .
$$

The first uses the edge ratio in (3). The second uses $1/Z_x\le L$ and stationarity. Replacing $S$ by its conditional expectation for a given comparison reduces each uncentered moment in the positive semidefinite order, by Jensen applied to every input vector on either side. Subtracting the mean also reduces each moment. The norm after centering is at most $2L$. For each fixed comparison the individual conditional expectations depend on separate samples, so the operator tail bound is $2nq$ for each of $\widehat P-P$ and the $2n$ differences $Q-P$.

For coordinate $j$ the centered mass has summands $(B-p)\nu_x/(Z_x\nu_j)$. Terms on impossible edges vanish. The envelope is $L$ and the summed variance is at most $L\sum_x \nu_x P_{xj}/\nu_j=L$. The scalar tail bound is $2q$.

### Conditional array bounds

Fix the retained data of one comparison and first take an array $G$ with $\|G\|_*\le1$ determined by those data. Stack the rows of $EG$ after multiplying each row $x$ by $\sqrt{\nu_x}$. The Euclidean norm of the resulting column is the Hilbert–Schmidt norm. Apply rectangular Bernstein to that column divided by $\sqrt{\nu_j}$. The larger matrix variance is bounded by the sum of expected squared lengths, because each outer product has norm equal to the squared length. The dimension factor is $nr+1$.

Here are the estimates **before** division by $\sqrt{\nu_j}$.

* In the row comparison, one uncentered forward contribution has length at most $\sqrt{\nu_j}/Z_j$. Its adjoint counterpart for destination $y$ has length at most $\nu_j/(Z_j\sqrt{\nu_y})$. Both are bounded by $L\sqrt{\nu_j}$ by (3). Subtracting their conditional means doubles the envelope at most. Summed second moments before centering are at most $\nu_j/Z_j$ and $(\nu_j^2/Z_j)\sum_y P_{jy}/\nu_y$, respectively. Both are at most $L\nu_j$, and subtracting the mean can only reduce them.
* In the column comparison a single residual is $(B-p)e_x(e_j-e_Y)^\top/Z_x$ in ordinary state coordinates. Its two actions have lengths bounded respectively by

$$
2|B-p|\frac{\sqrt{\nu_x}}{Z_x},
\qquad
|B-p|\frac{\nu_x}{Z_x}\sqrt{\frac1{\nu_j}+\frac1{\nu_Y}} .
$$

For a nonzero residual both $x\to j$ and $x\to Y$ are possible edges. Thus $\nu_x/Z_x\le L\min(\nu_j,\nu_Y)$ and $1/Z_x\le L$. Each length is at most $2L\sqrt{\nu_j}$. For the adjoint, square the bound and use $\nu_x/(Z_x\nu_j)+\nu_x/(Z_x\nu_Y)\le2L$ on one factor. The forward square uses $1/Z_x\le L$ on one factor. After taking conditional expectations either square is at most $4L p\nu_x/Z_x$, since $\mathbb E[(B-p)^2\mid Y]=p(1-p)$. Summing all observations gives at most $4L\nu_j$ by invariance. All vector contributions are conditionally independent and centered.

### How to choose a radius after seeing the data

Apply the last bound to $G=\operatorname{clip}_b(F)/b$ at each distinct positive row length of $F$. These at most $n$ radii are fixed given the retained data. Between two consecutive lengths the normalized array is affine in $1/b$, hence is a convex combination of its endpoint arrays. Below the smallest length it stays constant. Above the largest it decreases by a common scalar factor. Linearity and the triangle inequality give (2) for all positive radii. The zero radius and the zero array are immediate. This permits a later choice of $b$ that depends on the very observations that were removed.

Integrate each conditional failure probability over its own retained data. Including all choices of array, orientation and radius, the total failure probability is at most

$$
\big[(2n+1)2n+2n+8n^2(k+1)(nr+1)\big]q
\le20(k+2)n^3r\,q<\delta.
$$

Indeed $\eta\le1/8192$, so the exponent in $q$ has magnitude at least $27\eta^2/L=27\log s$. Now $(k+2)rn\ge4$ and $0<\delta<1$ suffice. This proves the concentration event.

## 4. Transport through a shifted resolvent

Work on the event of Section 3. For $X=P,\widehat P,Q$ and their adjoints we have $\|X\|\le1+16\eta$. Since $16T\eta\le1/512$, for $0\le i\le k$,

$$
\|X^i\|\le \exp(16k\eta)\le2,\qquad
\|R_X\|\le\frac1{1-\gamma(1+16\eta)}\le2H,\qquad
\|A_i(X)\|\le4H.
$$

The same upper bounds hold in maximum absolute row sum for $\widehat P$ and $\widehat P^\dagger$. Both are nonnegative, and Section 3 bounds the row sums of the adjoint. For $P$ and $P^\dagger$ the first two bounds improve to $1$ and $H$ in either norm, since both are Markov contractions. A row-sum bound controls the action on arrays in $\|\cdot\|_*$ by the triangle inequality.

For any two such matrices the exact identity is

$$
(A_i(X)-A_i(Y))F
=\gamma Y^iR_Y(X-Y)R_XF+
\sum_{h=0}^{i-1}Y^h(X-Y) A_{i-1-h}(X)F. \tag{3a}
$$

To see this, split off $Y^i(R_X-R_Y)$, use the inverse difference identity and telescope $(X^i-Y^i)R_X$. The order of the factors is essential. The sum is empty at $i=0$. Powers of a matrix commute with its own resolvent, so $A_i(X)^\dagger=A_i(X^\dagger)$.

First take $Y=P$ and $X=\widehat P$ or $Q$. Using the sharper population bounds in (3a) gives

$$
\|A_k(X)-M\|\le 32 H^2\eta+64kH\eta
\le 96e=:\epsilon<\Delta/8 . \tag{4}
$$

By the singular value perturbation inequality, the empirical and centered operators have positive $r$-th singular values and strict gaps at the truncation boundary. Their singular values differ from the population ones by at most $\epsilon$. In particular the tie rule cannot affect the estimate on this event.

## 5. Comparing two pairs of singular frames

Choose paired leading left and right singular frames $U,V$ of $\widehat M$ and $U_0,V_0$ of $A_k(Q)$ for each comparison. They are isometries from $\mathbb R^r$ to $\mathcal H$. Fix a deterministic selection from each matrix alone, including off the good event. This is possible on the finite experiment. The matrices $Q$ are stochastic, so their resolvents always exist. The arrays chosen in Section 3 are exactly

$$
A_i(Q)V_0,\quad A_i(Q^\dagger)U_0,\qquad 0\le i\le k.
$$

Each pair of centered frames thus depends only on its own retained observations.

Write $B_*=\max(\|U\|_*,\|V\|_*)$. For the current comparison at state $j$ let

$$
d=\max_{0\le i\le k}\max\left(
\|D A_i(\widehat P)V\|_{\rm HS},
\|D^\dagger A_i(\widehat P^\dagger)U\|_{\rm HS}
\right).
$$

Use (3a) with $X=\widehat P$, $Y=Q$, $F=V$, and also with their adjoints and $F=U$. The first term uses the index $0$ in $d$. Each residual has Hilbert–Schmidt norm at most $(4H+2k)d\le6Td$.

We record the separation argument used here and again in Section 7. For an operator $N$ form its self-adjoint dilation

$$
\mathcal D(N)=
\begin{pmatrix}0&N\\N^\dagger&0\end{pmatrix}.
$$

Its operator norm is $\|N\|$. Its leading $r$ positive eigenvectors are the paired singular vectors stacked and divided by $\sqrt2$ when the selected values are positive. Suppose self-adjoint operators $\mathcal A,\mathcal B$ have a selected eigenframe $Z$ of $\mathcal A$ with eigenvalues at least $a$, and a complementary eigenframe $Y$ of $\mathcal B$ with eigenvalues at most $b<a$. In these eigenbases $C=Y^\dagger Z$ satisfies

$$
C\Lambda-\Theta C=Y^\dagger(\mathcal A-\mathcal B)Z ,
$$

where $\Lambda,\Theta$ are the two diagonal eigenvalue matrices. In either Hilbert–Schmidt or spectral norm,

$$
(a-b)\|C\|\le\|Y^\dagger(\mathcal A-\mathcal B)Z\|. \tag{5}
$$

Indeed shift both diagonal matrices by the same scalar so that all entries are nonnegative. If the shift adds $u$, then multiplication on the right by $\Lambda+uI$ increases the norm by a factor at least $a+u$ by applying its inverse. Multiplication on the left by $\Theta+uI$ costs at most $b+u$. The reverse triangle inequality gives (5).

Take the empirical and centered dilations and their positive leading frames

$$
Z=2^{-1/2}\binom{U}{V},\qquad Z_0=2^{-1/2}\binom{U_0}{V_0}.
$$

The two residuals at $i=k$ stacked with this same normalization have Hilbert–Schmidt norm at most $6Td$. The separation from the centered complement, including all its zero and negative eigenvalues, is at least $\Delta-2\epsilon\ge3\Delta/4$ by (4). Taking the Hilbert–Schmidt version of (5) gives

$$
\|(I-Z_0Z_0^\dagger)Z\|_{\rm HS}\le8Td/\Delta.
$$

For completeness take a singular value decomposition $Z_0^\dagger Z=L_0\operatorname{diag}(c_\ell)R_0^\top$ and set $O=L_0R_0^\top$. The singular values $c_\ell$ are in $[0,1]$. Thus

$$
\|Z-Z_0O\|_{\rm HS}^2=2\sum_\ell(1-c_\ell)
\le2\sum_\ell(1-c_\ell^2)
=2\|(I-Z_0Z_0^\dagger)Z\|_{\rm HS}^2.
$$

Each block costs at most a further factor $\sqrt2$ after undoing the stack normalization. Hence

$$
\max\bigl(\|U-U_0O\|_{\rm HS},\|V-V_0O\|_{\rm HS}\bigr)
\le16Td/\Delta. \tag{6}
$$

The same rotation works for both frames and for every upper bound on the residual. Internal repeated singular values cause no problem.

## 6. Two bounds that close the argument

Take $F=A_i(\widehat P)V$, $F_0=A_i(Q)V_0$ or their adjoint counterparts with $U,U_0$. The estimates of Sections 4 and 5 give

$$
\|F-F_0O\|_{\rm HS}
\le6Td+4H\frac{16Td}{\Delta}
\le70HTd/\Delta,\qquad
\|F\|_*\le4HB_* .
$$

Set $b=4HB_*$. Each row of $F$ already lies in the ball of radius $b$. Orthogonal rotation commutes with projection onto this ball. Euclidean projection is nonexpansive row by row, so

$$
\|F-\operatorname{clip}_b(F_0)O\|_{\rm HS}
\le\|F-F_0O\|_{\rm HS}.
$$

For the corresponding $E=D$ or $D^\dagger$, apply (2) to $F_0$ at this radius, then use $\|E\|\le32\eta$ on the difference. It follows that

$$
\|EF\|_{\rm HS}
\le64\eta\sqrt{\nu_j}\,HB_*+2240(e/\Delta)d .
$$

Taking the maximum recovers $d$ on the left. Since $2240e/\Delta<1/2$, we obtain

$$
d\le128\eta\sqrt{\nu_j}\,HB_* . \tag{7}
$$

Reading row $j$ from a Hilbert–Schmidt bound costs $1/\sqrt{\nu_j}$, canceling precisely the factor in (7). Use the row comparison in the forward direction and the column comparison in the adjoint direction. The equalities in Section 2 now yield, for every $i\le k$,

$$
\max\left(
\|(\widehat P-P)A_i(\widehat P)V\|_*,
\|(\widehat P^\dagger-P^\dagger)A_i(\widehat P^\dagger)U\|_*
\right)
\le128\eta HB_* .
$$

Apply (3a) again with the population matrix on the left of each transition difference, in both orientations. The row-sum bounds give a factor at most $H+k\le2T$. Therefore

$$
\max\left(\|(\widehat M-M)V\|_*,
\|(\widehat M^\dagger-M^\dagger)U\|_*\right)
\le256eB_* . \tag{8}
$$

Write $\widehat\Sigma$ for the diagonal matrix of selected empirical singular values. By the equations $\widehat M V=U\widehat\Sigma$ and $\widehat M^\dagger U=V\widehat\Sigma$, a row attaining $B_*$ gives

$$
(\sigma-96e)B_*\le\widehat\sigma_r B_*\le W+256eB_* .
$$

Here $\|MV\|_*,\|M^\dagger U\|_*\le W$ because the frames are isometries. The condition $352e\le\sigma/2$ gives the second bound

$$
B_*\le 2W/\sigma. \tag{9}
$$

## 7. Finish the truncation estimate

Let $\widehat\Pi=VV^\dagger$ and $\Pi$ be the empirical and population leading right singular projections. Let $\widehat J,J$ be the projections onto the leading positive frames of the corresponding dilations. Apply (5) in spectral norm in each direction using (4). The two complementary components satisfy

$$
\|(I-J)\widehat J\|,\ \|(I-\widehat J)J\|
\le\frac{96e}{\Delta-96e}\le112e/\Delta.
$$

Use $\widehat J-J=(I-J)\widehat J-J(I-\widehat J)$. The lower right blocks are half the right singular projections. Consequently

$$
\|\widehat\Pi-\Pi\|\le448e/\Delta .
$$

Finally

$$
[\widehat M]_r-[M]_r
=(\widehat M-M)VV^\dagger+M(\widehat\Pi-\Pi).
$$

For input of norm at most one, $V^\dagger$ gives coefficients of Euclidean norm at most one. Equations (8) and (9) bound the first term in row norm by $512We/\sigma$. The second costs at most $448We/\Delta$. Since $\Delta\le\sigma$, their sum is at most $1024We/\Delta$. The conclusion depends only on the original observations. Forgetting the auxiliary draws preserves its probability. This proves (1).

## 8. A family where the distinction matters

Consider a corridor with rooms $0,\ldots,m$, $m\ge1$, and a binary light. At every step the agent tries to move right with probability $p=1/10$, left with probability $q=4/10$, and otherwise stays. A move through a wall leaves the room unchanged. Independently the light flips with probability $\theta/(400m)$ for an unknown $\theta\in[1,2]$. Fix $\gamma=1/2$, $k=10m$, $r=2$, with $Z$ samples per state.

The chain is reversible. The room distribution is proportional to $4^{-i}$ at room $i$, by detailed balance, and the light is uniform. The ratio between the most and least visited states is $4^m$, while on any edge it is at most four. Thus $L=5/Z$. Taking the maximum over all pairs would give $(1+4^m)/Z$.

We check that the gain survives the other terms in (1). Write $P_c$ for the room transition. In symmetric coordinates $I-P_c$ becomes $B^\top B$ where row $i$ of $B$ is $\sqrt p\,e_i^\top-\sqrt q\,e_{i+1}^\top$, $0\le i<m$. The diagonal of $BB^\top$ is $p+q=0.5$ and each adjacent entry is $-\sqrt{pq}=-0.2$. Its eigenvalues lie in $[0.1,0.9]$ by row sums of absolute off-diagonal entries. The nonconstant eigenvalues of the room chain therefore lie in this same interval. The full transition is a tensor product. Its two leading eigenfunctions are the constant and the sign of the light, with eigenvalues $1$ and $\lambda=1-\theta/(200m)$. All other eigenvalues lie in $[0,0.9]$.

The shifted resolvent transforms eigenvalues by $f(t)=t^{10m}/(1-t/2)$, increasing on $[0,1]$. Since $\lambda\ge1-1/(100m)$, Bernoulli’s inequality gives $\lambda^{10m}\ge0.9$. Thus

$$
\sigma_2=f(\lambda)\ge0.9/0.505,\qquad
\sigma_3\le 2(0.9)^{10m},\qquad \Delta>1.
$$

Both leading eigenfunctions have absolute value one at every state. Their part of $M$ has row norm at most $2\sqrt2$. The remaining part has spectral norm at most $2(0.9)^{10m}$. Even converting this tail by the worst state weight costs little here, since $\nu_{\min}\ge(3/8)4^{-m}$. Self-adjointness gives

$$
W\le 2\sqrt2+2\sqrt{8/3}\,[2(0.9)^{10}]^m<6 .
$$

Consequently, at any fixed target accuracy in $(0,1)$, a sufficiently large constant times $m^2\log((m+1)/\delta)$ samples per state suffices in (1). The constant can depend on the target accuracy. An all-pairs substitution in the same bound would insert an exponential factor into this sufficient sample count. The second retained value $f(\lambda)$ depends on $\theta$, even though the supplied invariant law does not. This comparison concerns sufficient bounds for the empirical estimator. Obtaining the required samples along a single trajectory is a separate exploration problem.

## 9. Correspondence with the certificate

The [Lean file](lean/Solution.lean) checks component lemmas and a conditional reduction. Here is how the written proof supplies the data of [the last proposition](lean/Solution.lean#L3850-L3877).

* Use the finite support of the augmented experiment in Section 2 as the sample space. The observation map forgets all companion draws. Its image has exactly the product law of the original samples because the conditional law of the companions at each observation sums to one. Using positive atoms avoids any need to define witnesses on impossible edges. Retained values for the different comparisons can be tagged in a common finite disjoint union.
* The operator and mass failure events are the failures of items 1 and 2 in Section 3, with one operator test per matrix. For a clipping test use the retained arrays of Section 5 and choose its radius to be the length of its indexed row. Repetitions do no harm. At radius zero the failure set is empty. Section 3 establishes the three required tail inequalities by rectangular Bernstein.
* Use $\mathbb R^r$ for row vectors and $\mathcal H$ for inputs. Index the $2(k+1)$ tests by orientation and power. In the [comparison](lean/Solution.lean#L3539-L3558) the two operators on arrays are $A_i(\widehat P)$ and $A_i(Q)$ or their adjoints. The starting frames are $V,V_0$ forward and $U,U_0$ backward. The local error is $D$ or $D^\dagger$. Multiplication on state coordinates commutes with the common row isometry given by $O$. Sections 3 and 4 give its noise and power bounds, radius tests and empirical row bounds. The argument in Section 5 applies to any upper bound on the indicated residuals. The principal directions defining $O$ depend only on the frames.
* In the [truncation data](lean/Solution.lean#L3632-L3652), use the full transition differences in the two orientations. Section 2 gives each required local copy on **all** input arrays. Take the two residuals in (8), with the forward one first. The population transfer uses (3a) with any supplied uniform transition bound. Equations (4) and (9) and their derivations supply the singular value comparison and the maximizing row. The two complementary norms and the right-projector difference are those of Section 7.
* For the [action on an input](lean/Solution.lean#L3782-L3793), take the coefficient map $V^\dagger$, a contraction. The output matrices in the reduction are $M,\widehat M$ in ordinary function coordinates and the right projections are $\Pi,\widehat\Pi$. Their action identity is the last decomposition of Section 7 evaluated at one coordinate.

The probability inequality for independent matrices, the concrete sampling and spectral instantiations just described, and the corridor example are written arguments. The [scope note](review/scope.md) lists the exact formal coverage. The [literature note](review/literature.md) traces the question to Dubail, Stojanovic and Proutière and discusses prior work. Human technical review is pending.
