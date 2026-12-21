# Which successor laws fit on a sphere?

**Answer to [FRL-026, revision 1](../../../questions/FRL-026/v1/).** In dimension $d$, use $d$ present observations as references. For the future encoder, read the corresponding log density ratios. For the present encoder, compute correlations against the same rows. One linear transformation of both lists suffices exactly when the model exists.

The dimension itself is observable. The range and variance of the centered log density ratio determine it. A pair of transition laws on a ring will show why even matching the symmetry of the sphere can be insufficient.

## 1. The population question

Let $P$ be a probability law on the product of two measurable spaces with marginals $\mu$ and $\nu$. The present $x$ and future $y$ can take values in different spaces. All assertions about pairs below are almost everywhere under the **independent** product $\mu\otimes\nu$.

An exact fit requires a density $r=dP/d(\mu\otimes\nu)$. It also requires measurable unit vectors $A(x), B(y)$ in $\mathbb R^d$, $d\ge 2$, and constants $C,t>0$ such that

$$
r(x,y)=C\exp\big(t\,A(x)^\top B(y)\big),
\qquad B_\#\nu=\sigma_d.
$$

Here $\sigma_d$ is uniform probability on the unit sphere and $B_\#\nu$ is the distribution of the future vector. We impose no marginal condition on $A$. This is the spherical specialization of [Myers’s compatibility question](https://www2.eecs.berkeley.edu/Pubs/TechRpts/2025/Archive/EECS-2025-2.pdf#page=191), using [Eqs. 9.13–9.15](https://www2.eecs.berkeley.edu/Pubs/TechRpts/2025/Archive/EECS-2025-2.pdf#page=183).

Reject any law without that density. Also reject zeros on a set of positive product measure or a log ratio that is unbounded in essential absolute value. Each violates the display. Choose any finite measurable version of the density, replacing exceptional values by one where needed. Define

$$
\ell=\log r,\quad a=\mathbb E_{\mu\otimes\nu}\ell,\quad
V=\mathbb E_{\mu\otimes\nu}(\ell-a)^2.
$$

These averages use independent draws, even if the original data are correlated. Write $L=\ell-a$.

## 2. The interval and the dimension

**Theorem 1.** Every exact fit has $a=\log C<0$ and $V=t^2/d$. For $\mu$-almost every $x$ the smallest closed set containing $L(x,Y)$ with probability one under $Y\sim\nu$ is precisely $[-t,t]$. Thus an essentially finite-valued density row on a positive mass of present states rules out every dimension. When a fit exists, the half-width $t$ and the ratio $t^2/V$ give its unique precision and dimension.

**Proof.** Orthogonal invariance gives a uniform point $Z$ mean zero and second moment $I/d$. Reflections cancel the cross terms and permutations equalize the diagonal entries. Their sum is one. For a unit $u$, the mean and second moment of $u^\top Z$ are therefore zero and $1/d$. Apply this conditionally to a fixed regular row of $\ell$ to obtain the formulas for $a$ and $V$.

Row normalization gives $C\,\mathbb E\exp(tu^\top Z)=1$ with $u=A(x)$. The random projection has positive variance, so strict Jensen gives $C<1$.

Every open cap on the sphere has positive mass. Indeed, finitely many rotated copies cover the compact sphere. A unit vector in a plane through $u$ can have any projection in $[-1,1]$ onto $u$. The preimage of each open interval meeting this range is relatively open and nonempty. Thus the whole interval is essential, including both endpoints. The endpoints need not have atoms. This proves the claim.

## 3. A necessary and sufficient test

After the preliminary checks, fix $d\ge 2$. Reject $V=0$. Set $t=\sqrt{dV}$, $C=e^a$ and $f(x,y)=L(x,y)/t$. For a tuple of present observations $x_1,\ldots,x_d$ define the two vectors of readings

$$
q_i(y)=f(x_i,y),
\qquad p_i(x)=d\int f(x_i,y) f(x,y)\,d\nu(y).
$$

Only tuples with bounded rows up to null sets are needed. For exceptional $x$, set an undefined integral to zero. The standard measurable integral construction gives measurable readings.

**Theorem 2.** The model exists if and only if some such tuple and some real $d\times d$ matrix $W$ pass all three checks below.

1. The vectors $W p(x)$ and $W q(y)$ have norm one almost everywhere under their respective marginals.
2. The law of $W q(Y)$ under $\nu$ is $\sigma_d$.
3. $f(x,y)=(W p(x))^\top W q(y)$ for almost every pair.

Every solution can be recovered this way up to null sets of the two marginals. Any two solutions differ only by a common orthogonal transformation almost everywhere.

The search is over finitely many observations and a matrix. Each check still concerns a population law. This is an exact criterion, with no claimed finite-sample stopping rule.

### Why reference rows exist

Suppose there is a solution. For each unit vector $v$ put

$$
H(v)=C\int \exp\big(t A(x)^\top v\big)\,d\mu(x).
$$

Column normalization gives $H(B(y))=1$ for almost every $y$. Dominated convergence gives continuity. Since $B(Y)$ has full support on the sphere, $H(v)=1$ for **every** unit vector.

On any set of present observations of full measure, the vectors $A(x)$ must span $\mathbb R^d$. Otherwise take a unit vector perpendicular to their span. At that vector $H(v)=C$, contradicting $C<1$. This is where the second marginal equation does real work.

Fubini supplies a full-measure set of present observations on which $f(x,y)=A(x)^\top B(y)$ for almost every $y$. Pick $d$ independent directions from this set and let $D$ have rows $A(x_i)^\top$. The common exceptional set in the $d$ chosen rows has measure zero. Then

$$
q(y)=D B(y),\qquad
p(x)=d D\,\mathbb E[B(Y)B(Y)^\top] A(x)=D A(x).
$$

Hence $W=D^{-1}$ recovers both encoders. No evaluation of the score on a prescribed null set was used.

### Why passing is enough

Take $A(x)=W p(x)$ and $B(y)=W q(y)$, replacing nonunit outputs on the two exceptional sets by a fixed unit vector. The changes are measurable and their lifts to the product space have measure zero. They preserve the future law. Exponentiating check 3 yields the required density with the computed constants.

This also handles the choice of density version. Passing for one version gives an exact fit. Necessity then supplies good rows for any other measurable version, though the particular reference observations can change.

### Why the same rotation or reflection acts on both sides

Suppose $(A,B)$ and $(A',B')$ both fit. Theorem 1 fixes $C,t,d$. Choose reference rows valid for both fits, with the primed directions independent. Then $B'=D'^{-1}D B$ almost everywhere. The linear map $U=D'^{-1}D$ preserves norm on a full-measure set of sphere points. By continuity and full support it preserves norm on the entire sphere, hence on the whole space by homogeneity. It is orthogonal.

For almost every $x$, the vector $U A(x)-A'(x)$ has zero dot product with $B'(Y)$ almost surely. Its squared length is $d$ times the expected square of this projection. Thus it vanishes.

## 4. Removing the matrix search

The next refinement is a written corollary. Its proof uses a standard fact about spherical kernels, for which we give a direct argument. See [prior work](review/literature.md).

**Corollary.** For an exact fit, almost every tuple of $d$ independent present observations works. Form the observable matrix

$$
G=d\int q(y)q(y)^\top\,d\nu(y).
$$

For almost every tuple, $G$ is positive definite and $W=G^{-1/2}$ passes all three checks. Conversely, passing with this matrix for even one admissible tuple suffices. Thus in the population problem one can draw a tuple and use the positive definite inverse square root, declaring failure if the matrix is singular.

**Proof.** First, the present direction is itself uniform. Write $\eta=A_\#\mu$ and $\delta=\eta-\sigma_d$. The potential of $\eta$ under $K(u,v)=\exp(tu^\top v)$ is $1/C$ everywhere on the sphere by the column argument. The potential of $\sigma_d$ is constant by invariance and equals $1/C$ by row normalization. Therefore

$$
0=\iint K(u,v)\,d\delta(u)\,d\delta(v)
=\sum_{n=0}^\infty\frac{t^n}{n!}
\left\|\int u^{\otimes n}\,d\delta(u)\right\|^2.
$$

The exponential series converges absolutely and uniformly here. The norm on tensors is the Euclidean norm of their coordinate arrays. Every coefficient is positive, so all polynomial moments agree. Polynomial restrictions contain constants and separate points. By Stone–Weierstrass they are uniformly dense in the continuous functions on the sphere, proving $\eta=\sigma_d$.

A proper linear subspace has zero spherical mass. To see this, induct on its dimension starting at the origin. For a $k$-dimensional subspace with $k<d$, rotate its last basis direction through infinitely many distinct lines in the orthogonal complement of the first $k-1$ directions. The resulting subspaces have equal mass and pairwise intersections of measure zero by induction. Their common mass must vanish.

Independence now makes the directions in $D$ linearly independent almost surely by successive conditioning. Thus $G=D D^\top$ almost surely, and $G^{-1/2}D$ is orthogonal. Applying this common transformation to a solution preserves both dot products and uniformity. Sufficiency follows from Theorem 2.

This argument rules out atoms in either observation marginal, even on a general measurable space. On a positive-mass atom, the preimage of each member of a countable separating family of Borel sets on the sphere has either zero or full relative measure. Intersecting the countably many full-measure choices gives a set where the map is constant, contradicting the lack of point masses in the uniform law. The interval obstruction in Theorem 1 can rule out a law even with two continuous marginals.

## 5. Two walks with the same symmetry

Let $x$ be uniform on the circle and put $y=x+\theta$ modulo $2\pi$, with an independent turn $\theta$. In each example the future marginal is uniform by translation invariance. Consequently the density ratio equals the density of the turn relative to uniform angle.

**Exponential weights.** Take $r(x,y)=e^{t\cos(y-x)}/Z(t)$ for $t>0$, where $Z(t)$ averages the numerator over a uniform turn. The unit vectors at the two angles solve the problem in dimension two. In the test, using references $0$ and $\pi/2$ gives $q(y)=(\cos y,\sin y)^\top$, $p(x)=(\cos x,\sin x)^\top$ and $G=I$ for this continuous version.

**Linear weights.** Take $r(x,y)=1+\lambda\cos(y-x)$ with $0<\lambda<1$. Each log row has range from $\log(1-\lambda)$ to $\log(1+\lambda)$. The midpoint is $\frac12\log(1-\lambda^2)$. Pairing a uniform turn $\Theta$ with $\Theta+\pi$ gives the actual mean under independent draws,

$$
a=\tfrac12\mathbb E\log(1-\lambda^2\cos^2\Theta)
>\tfrac12\log(1-\lambda^2).
$$

The strict inequality holds because $|\cos\Theta|<1$ almost surely. After centering, the interval is asymmetric. Theorem 1 rules out every allowed dimension despite the symmetry and strictly positive density.

These examples concern the exact population score. Optimizing a contrastive loss on finite data, tolerating approximation or allowing a state-dependent scale changes the question.

[Lean correspondence](review/scope.md) · [Earlier results](review/literature.md) · [Exercise](exercise.md)
