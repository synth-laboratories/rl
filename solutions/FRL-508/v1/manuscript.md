# A tie criterion for changing a finite policy ranking

Fix a finite list of stationary randomized policies. The reward, initial law and discount stay fixed while both transition kernels may vary. A legal kernel lets every state be reached with positive probability from the initial law by some choice of actions. States in its support already qualify. The path can depend on the destination, independently of the policy list. “Closed form” here means finitely many Boolean operations on signs of polynomials in the inputs for each set of dimensions. The number of operations can be large.

Write $r_i(s)=\sum_a\pi_i(a\mid s)R(s,a)$. There is a [requested pair](../../../questions/FRL-508/v1) exactly under the following conditions.

1. $\gamma>0$.
2. Three policies $i,j,k$ have $J_P(i)=J_P(j)\ne J_P(k)$ at one reachable kernel $P$.
3. Policies $i$ and $j$ are distinct, and there is no scalar $c$ for which $r_i=r_j=c\mathbf1$.

The criterion uses one tied ranking. Its structural content comes from the third condition, which requires only the supplied task and policy entries. Section 2 gives an equivalent test using three state-value vectors and local linear systems. Section 3 expands it to a dimension-indexed finite sign formula in the input entries alone, with no free kernel or root-finding oracle. This last expression can be very large. Section 4 identifies the first or second order at which a tie splits.

Call two policies **inseparable** when their returns agree at every stochastic kernel, including unreachable ones. Density of full-support kernels and continuity give the same definition if only reachable kernels are used. At zero discount no ranking can change. Assume positive discount below.

## 1. Why a single tie suffices

Let $m$ be the state count. For each policy $i$ write $r_i$ for its vector of expected one-step rewards by state, $P_i$ for the stochastic matrix obtained by action averaging and $A_i=I-\gamma P_i$. Write $\nu$ for the initial distribution as a column. Define polynomials in the independent row coordinates of the transition model by
$$
d_i=\det A_i,\qquad b_i=\nu^\top\operatorname{adj}(A_i)r_i,
\qquad F_{ij}=b_i d_j-b_j d_i .
$$
Eliminate the last entry of every row as one minus the others. For every stochastic kernel $P$, $d_i(P)>0$. Indeed $I-tP_i$ is invertible by the Neumann series for $0\le t\le\gamma<1$ and its determinant is continuous and starts at one. Therefore $J_P(i)=b_i(P)/d_i(P)$, and $F_{ij}$ has the sign of $J_P(i)-J_P(j)$.

If two nonconstant weak orders differ with no strict reversal, some comparison is tied in one and strict in the other. This exhibits the required tie. Conversely suppose such a tie occurs at $P$. The polynomial $F_{ij}$ for its pair is nonzero. Because the product of row simplices has nonempty interior in the independent coordinates, all nonzero comparison polynomials can be made simultaneously nonzero at a full-support kernel $R$. A direct proof uses their nonzero product and the fact that a real polynomial vanishing on an open box is identically zero. The zero-dimensional case has only constant polynomials.

Consider $P_t=(1-t)P+tR$. Each separable pair has a univariate comparison polynomial nonzero at $t=1$, with finitely many zeros. Continuity preserves all of $P$'s strict comparisons for sufficiently small $t>0$ because the list is finite. Choose any such $t$ outside the finite union of exceptional roots. Then $P_t$ has full support, is reachable, preserves every strict comparison, and simultaneously breaks every separable tie. Both rankings are nonconstant. There is no strict reversal, and the orders differ. This gives arbitrarily close witnesses.

A kernel with a tie only at the boundary of the reachable family is allowed if it is itself reachable. A tie only at an unreachable kernel is insufficient.

### Which ties can be broken?

For each state $b$, consider a reset kernel sending every row to $b$. The discounted return is
$$
\nu^\top r_i+\gamma r_i(b)/(1-\gamma).
$$
Equality of these returns for all $b$ implies $r_i=r_j$. Indeed the difference of the two reward vectors must first be constant, then zero. If the common vector $r$ is constant, the policies are inseparable. Identical policies are also inseparable.

Suppose $r$ is nonconstant and the policies differ on the probability of $a$ at $b$. Choose $u$ with $r(u)\ne r(b)$. Modify the reset kernel only at $(b,a)$, sending this row to $u$. Write $p=\pi_i(a\mid b)$, $V=V_i$ and $z=p(V(u)-V(b))$. The Bellman equations give
$$
z=\frac{p(r(u)-r(b))}{1+\gamma p},\qquad
(1-\gamma)J(i)=(1-\gamma)\nu^\top r+\gamma r(b)+
  [\gamma^2+(1-\gamma)\gamma\nu(b)]z.
$$
The bracket is strictly positive and $p/(1+\gamma p)$ strictly increasing. Thus the two returns differ. This proves the third condition and shows that $m+m(m-1)|A|$ deterministic probes suffice to distinguish every separable pair. They need not be legal witnesses themselves. Section 1 uses them only to certify that a polynomial is nonzero. The third policy in the criterion exists precisely because the tied ranking is nonconstant.

## 2. Three value vectors and a reachability graph

Fix a triple meeting the task-only test. For each $\ell\in\{i,j,k\}$ introduce a state-value vector $v_\ell\in\mathbb R^m$. Require
$$
\nu^\top v_i=\nu^\top v_j\ne\nu^\top v_k .
$$
For each state $s$ form a local polytope $C_s$ of matrices $x=(x_{at})_{a,t}$ by the constraints
$$
x_{at}\ge0,\quad \sum_t x_{at}=1,\quad
v_\ell(s)-r_\ell(s)=\gamma\sum_{a,t}\pi_\ell(a\mid s)x_{at}v_\ell(t)
\quad(\ell=i,j,k).
$$
Require each $C_s$ nonempty. Draw an edge $s\to t$ if some point in $C_s$ has $x_{at}>0$ for some $a$. Require all states reachable in this graph from the initial support.

These tests are exact. Necessity follows from the rows of any witnessing kernel. For sufficiency, take at each state one feasible point for each permitted outgoing edge and average them, keeping any feasible point if there were no such edge. Linear equalities persist and all the permitted edges have positive mass simultaneously. The resulting kernel is reachable. Its three Bellman systems have unique solutions, so the supplied vectors are its actual values. This verifies the rank condition of §1. Equivalently one can realize a witness with a sparse row at each state by preserving only the edges in a rooted reachability forest when taking averages.

### Compiling the test to signs

For fixed values each $C_s$ is the intersection of a product of simplices with three further linear equations. Every nonempty such polytope has a vertex. Positive mass at a given entry, if possible at all, occurs at a vertex by maximizing that entry. At a vertex the columns of the equality matrix on its positive support are independent, since a dependence would permit a small feasible perturbation in both signs. Thus the support size is at most $|A|+3$. Enumerate the supports up to that size and the square nonsingular row submatrices on them. Solve each by Cramer's rule with the other entries zero, checking nonnegativity and every original equality. The empty or lower-rank cases are covered by the smaller supports. Rational expressions are used only where their denominators are nonzero. One can test each sign by multiplying its numerator by its denominator. This gives finite polynomial sign predicates in the task data and the three value vectors, including all edge predicates. Reachability requires paths of length at most $m-1$.

Call their conjunction, including the return comparisons, $B_{ijk}$. Write $z_1,\ldots,z_{3m}$ for the three value vectors' entries. With the sign operator in §3, the final test is
$$
\boxed{\quad
(\gamma>0)\ \land\ \bigvee_{i,j,k\ {\rm passing\ condition\ 3}}
\mathcal E_{z_1}\cdots\mathcal E_{z_{3m}} B_{ijk}.
\quad}
$$
Here the test for common constant rewards uses just equalities of entries. The operation count can be large, but the number of coordinates eliminated per triple does not grow with the action count or with the policy list.

## 3. A finite expansion with no remaining search

Here is a constructive definition so that $\mathcal E$ does not hide a feasibility oracle. For any fixed input dimensions the operations may be fully expanded to a finite Boolean combination of polynomial signs in the supplied data.

Let a bracket $B$ depend on signs of $f_1(z),\ldots,f_p(z)$ with coefficients in the remaining variables. Split into finitely many sign cases on leading coefficients, dropping vanishing leading terms, and retain zero or constant polynomials with their known signs. The two sign vectors at $\pm\infty$ use the actual leading coefficient and parity, with the usual zero convention. If there are no nonconstant polynomials, return the value of $B$ on the constant signs.

Otherwise let $P$ be the product of the nonconstant polynomials and $G=P P'$. Every realizable sign vector occurs at a root of $G$ or on one of the two unbounded tails. Indeed the bounded components of the complement of the real roots of $P$ contain roots of $P'$ by Rolle's theorem. This also works if $P$ has repeated roots or no real roots.

For $\alpha\in\{0,1,2\}^p$ put $w_\alpha=\prod f_i^{\alpha_i}$. If $D=\deg G$, form the $D$ by $D$ real symmetric matrix with entries indexed from zero
$$
H_\alpha(a,b)=\operatorname{Tr}\bigl(M_{z^{a+b}w_\alpha}\bigr),\qquad
M_f:\mathbb R[z]/G\longrightarrow\mathbb R[z]/G,\quad h\mapsto fh.
$$
These are polynomial remainders in the monomial basis. Let $t_\alpha$ be the signature, positive eigenvalue count minus negative eigenvalue count. It equals the sum of signs of $w_\alpha$ over the **distinct real roots**. For a proof, split the quotient by powers of distinct real irreducible factors. The trace forms are orthogonal across factors. On a real primary component of multiplicity $h$, the trace is $h$ times evaluation, as seen in the basis of successive powers of the linear factor. Its form gives one signed square or zero. On a conjugate pair of multiplicity $h$ the trace is $2h$ times the real part of complex evaluation. The form on the evaluation plane is a nonzero real multiple of $\operatorname{Re}(wz^2)$ or zero. For $w\ne0$ the two eigenvalues have opposite signs. Nilpotent directions contribute zero. This proves the signature identity including multiplicities.

For $\sigma\in\{-1,0,1\}^p$ define
$$
N_\sigma=\left[(V^{-1})^{\otimes p}t\right]_\sigma,\qquad
V=\begin{pmatrix}1&1&1\\-1&0&1\\1&0&1\end{pmatrix}.
$$
The columns are indexed by $-1,0,1$ and rows by powers $0,1,2$, with $0^0=1$. The signature identity gives $t=V^{\otimes p}N$ where $N_\sigma$ counts distinct real roots giving sign vector $\sigma$. The matrix is invertible. Return the disjunction of the two tail evaluations and all $B(\sigma)\land[N_\sigma>0]$.

For explicit sign-only evaluation of each signature, pivot by congruence on a nonzero diagonal, add its sign and continue on the Schur complement. If the entire diagonal vanishes but an off-diagonal entry is nonzero, replace one basis vector by the sum of the corresponding two vectors to obtain a nonzero pivot. The zero matrix has signature zero. Every branch has bounded length since the dimension falls after each pivot. Denominators appear only on branches where they are nonzero. Replace a rational sign by the sign of numerator times denominator. Each branch therefore uses only polynomial signs in the remaining variables. Taking all finitely many branches implements the operator and eliminates one variable. Iterating produces the advertised criterion.

This expression is a dimension-indexed finite sign formula and a structural tie condition. It provides no guarantee of an efficient small test. The reduction from two kernels to one nonconstant ranking with a breakable tie is what makes the condition informative beyond general real quantifier elimination.

## 4. How fast can a tie split?

For the finite family at any legal kernel $P$, one can choose a single full-support $R$ such that, for each separable pair tied at $P$,
$$
|J_{P+t(R-P)}(i)-J_{P+t(R-P)}(j)|\ge c t^2
\qquad(0<t<t_0)
$$
for common positive constants $c,t_0$. At a full-support $P$ the exponent can be one. Constants are instance dependent.

To prove this, extend the rational functions locally to the affine space of row sums one. Write $G_i=(I-\gamma P_i)^{-1}$, $V_i=G_i r_i$, $d_i^\top=\nu^\top G_i$ in this section, and $D_i$ for the policy average of a row-sum-zero perturbation $D$. Differentiating the Bellman equation gives
$$
\partial_D V_i=\gamma G_iD_iV_i,\qquad
\partial_D J_i=\gamma\sum_{s,a} d_i(s)\pi_i(a\mid s)D_{s,a}^\top V_i.
$$
Suppose the first derivatives of two tied policies agree in every direction. Varying all rows by the same vector of sum zero shows that $V_i-V_j$ is constant, since $\sum_s d_i(s)=\sum_s d_j(s)=1/(1-\gamma)$. The tie makes that constant zero. The common $V$ is nonconstant for a separable pair, since otherwise both immediate reward vectors would equal the same constant. Varying one row at a time now shows
$d_i(s)\pi_i(a\mid s)=d_j(s)\pi_j(a\mid s)$ for all $s,a$. Thus the policies agree on their common visited set. This is the entire state space at full support.

Otherwise they must differ at some unvisited state $b$. Choose a visited state $c_0$ in the initial support. Since both diagonal resolvent entries at $b$ are positive, the vectors $G_i(b,b)\pi_i(\cdot\mid b)$ and $G_j(b,b)\pi_j(\cdot\mid b)$ differ, as seen by normalizing. Pick an action $a$ witnessing this. Let $Y$ change just $(b,a)$ by a zero-sum row $y$ with $y^\top V\ne0$. Let $X$ add $e_b-e_{c_0}$ to every row. The mixed derivative is
$$
\partial^2_{X,Y}J_i=\gamma^2\nu^\top G_i
 (X_iG_iY_i+Y_iG_iX_i)V
 =\frac{\gamma^2}{1-\gamma}G_i(b,b)\pi_i(a\mid b)y^\top V .
$$
Here $d_i(b)=0$ and $G_i(c_0,b)=0$ since all entries of $G_i$ are nonnegative and $\nu(c_0)>0$. The expression differs for $j$. Some diagonal second derivative of the difference is therefore nonzero by polarization.

The directions used in the derivative calculation need not be feasible at the boundary. They show that the first nonvanishing homogeneous polynomial in the direction has degree at most two and is not identically zero on the row-sum-zero space. The directions $R-P$ with $R$ of full support contain a relatively open set there. Avoid the zero set of the product of these leading polynomials for the finite list of breakable ties. Taylor expansion and finiteness give the common constants. Continuity preserves the old strict comparisons at the same time.

### Quadratic is sharp at a boundary

Start in state zero. Rewards are the state bit. Under the first two policies, action $A$ at zero stays at zero. An unused action $B$ there goes to one, ensuring reachability. In state one both actions stay at one and the two policies choose different actions. A third policy takes $B$ at zero, so the first two tie below the third. Their state values and discounted state-action occupancies at the initial kernel coincide, making every first derivative of their difference vanish.

Now send $A$ at zero to one with probability $t$ and use return probabilities $t$ and $2t$ at one for the different actions. One may also give $B$ at zero probability $t$ of staying at zero. For $0<t<1/2$ the kernel has full support. A two-state chain with switch probabilities $p,q$ has start return $\gamma p/[(1-\gamma)(1-\gamma+\gamma(p+q))]$. Thus the split is exactly
$$
\frac{\gamma^2t^2}{(1-\gamma)(1-\gamma+2\gamma t)(1-\gamma+3\gamma t)}.
$$
The data of the task are fixed as $t$ varies. The witness demonstrates a quadratic change of preference under model perturbation even with two states.
