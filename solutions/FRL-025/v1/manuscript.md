# Six states separate row mixing from singular concentration

## Abstract

Can the normal-chain inequality for shifted successor representations extend to arbitrary finite Markov chains? We construct a six-state family with strictly positive invariant law. Every chain reaches stationarity in three steps from every start. Its largest squared one-step row norm is two, but the singular concentration of its square diverges as a pair of states becomes rare. This rules out even a finite universal multiplicative factor. The same family separates the corresponding discounted quantities for every fixed discount below one. The construction uses a centered operator whose cube vanishes. The singular function left after squaring lives on the rare pair. The result concerns the universal comparison and leaves room for bounds depending on the smallest stationary mass.

## Which norm and which singular vectors?

Let $P$ be a row-stochastic matrix acting on functions, with invariant probability $\nu$ of full support. Write $\langle u,v\rangle=\sum_x\nu_x u_x v_x$. The adjoint is $D_\nu^{-1}P^\top D_\nu$. For a matrix $A$, let $\sigma_i$ be its singular values and $\psi_i$ the orthonormal **left** singular functions in this inner product. Define

$$
\xi(A)=\max_x\sum_i\sigma_i\psi_i(x)^2,\qquad
R(A)=\max_x\sum_y A_{xy}^2/\nu_y.
$$

The second expression is the squared operator norm from weighted $L^2$ to the maximum norm. Each row acts by inner product with its density $A_{xy}/\nu_y$. Cauchy–Schwarz gives the bound and the normalized maximizing row attains it whenever the matrix is nonzero.

[Dubail, Stojanovic and Proutière, Appendix G.2](https://arxiv.org/pdf/2509.05193v3#page=45) give the normal-chain comparison. We test whether $\xi(P^{2k})\le R(P^k)$ holds without normality for every integer $k\ge1$. We will violate it already at $k=1$.

## The construction

Fix $0<t\le1/2$. Use the following probability vector and functions. The first row gives six individual state masses.

| | 1 | 2 | 3 | 4 | 5 | 6 |
|---|---:|---:|---:|---:|---:|---:|
| $\nu$ | $t^2/2$ | $t^2/2$ | $(1-2t^2)/4$ | $(1-2t^2)/4$ | $1/4$ | $1/4$ |
| $f$ | 1 | −1 | 0 | 0 | 0 | 0 |
| $g$ | 0 | 0 | 1 | −1 | 1 | −1 |
| $h$ | 1 | 1 | 1 | 1 | −1 | −1 |

The masses are strictly positive and sum to one. The functions are centered and mutually orthogonal with squared norms $t^2,1-t^2,1$, respectively. Define

$$
P_{xy}=(1+f_xg_y+g_xh_y)\nu_y.
$$

For each row only one of $f_x,g_x$ is nonzero. The density lies between zero and two. Centering gives row sums one and invariance. Its square averages to at most two in each row, since a number in $[0,2]$ squares to at most twice itself. Rows with $|g_x|=1$ attain two.

Let $\Pi$ project onto the constants. Use $u\otimes v$ for the operator mapping $a$ to $u\langle v,a\rangle$. The centered part of $P$ satisfies

$$
N=f\otimes g+g\otimes h,\qquad
N^2=(1-t^2)f\otimes h,\qquad N^3=0.
$$

Since $N\Pi=\Pi N=0$, we have $P^3=\Pi$. In particular the chain is irreducible and aperiodic. It is nonnormal, since $Nf=0$ while $N^\dagger f=t^2g$.

## The exact failure

The two terms of $P^2=\Pi+N^2$ are its entire nonzero singular decomposition. The constant pair contributes one. The other pair consists of $f/t$ on the left and $h$ on the right, with singular value $t(1-t^2)$. Centering makes each function orthogonal to the constant on its side. Any remaining right direction orthogonal to both is annihilated. Thus

$$
R(P)=2,\qquad \xi(P^2)=1+(1-t^2)/t.
$$

At $t=1/2$ the right expression is $5/2$. Letting $t$ decrease to zero gives an unbounded ratio. No change in the number of states or in the time to exact stationarity was needed.

## Discounted successor matrices

Fix $0\le\gamma<1$, put $H=1/(1-\gamma)$ and define $M_i=P^i(I-\gamma P)^{-1}$. The geometric series converges in maximum operator norm. Since every power from the third onward is $\Pi$,

$$
M_2=H\Pi+N^2,\qquad M_1=P+\gamma M_2,\qquad M_2=PM_1.
$$

All positive powers of $P$ have row densities at most two by convex averaging. Thus $M_1$ has row densities at most $2H$ with mean $H$, giving $R(M_1)\le2H^2$. The constant singular value of $M_2$ becomes $H$ while the other pair stays unchanged. Consequently $\xi(M_2)=H+(1-t^2)/t$ exceeds any fixed multiple of either $H R(P)$ or $H R(M_1)$ for small enough $t$.

## Interpretation

The shift removes information rapidly but localizes the surviving distinction before it disappears. The counterexample refutes the universal bound. It leaves open the best dependence on small masses and restrictions on nonnormality. It does not violate the comparison for each prescribed $k$.

[Solution.lean](lean/Solution.lean) proves `checkedSixState` and `checkedNoConstant`. The latter uses the two resolvent identities above, which determine the matrices uniquely by the convergent geometric series. [Scope review](review/scope.md) · [Prior work](review/literature.md) · [Version and credits](README.md)
