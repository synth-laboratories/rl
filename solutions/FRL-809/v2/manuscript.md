# Last-iterate forgetting and the cost of steps near instability

**FRL-809 · Second submission.** There are two ways that a last iterate can be worse than its average. An exact projection can undo progress on many previous tasks. A stochastic gradient step near the stability threshold can put a large fraction of the remaining loss at the time of evaluation. The sharp rates depend on which features of the model are held fixed.

## Results

Throughout, $R$ bounds distance to a common solution. Each loss is convex, $\beta$-smooth and minimized at that solution. Subtract the minimum from each loss. Gradient moments average the squared norms of individual gradients over the indicated tasks. Write $b=\eta\beta$ for the step in units of inverse smoothness and $\delta=2-b$. Constants in the comparisons below are numerical. Dimension and the number of constraints can grow with the horizon. The quantities on the left are worst-case expectations over the stated class.

* **Quadratics, Part Q.** For independent and identically distributed Hessians, including noncommuting ones, the expected loss at a point obtained after $T-1$ updates has order
  \[
    R^2\min\left\{\beta,\frac{1}{\eta\,\delta^{3/2}T}\right\},
           \qquad 0<\delta\le1/16 .
  \]
  The first submission proved the lower bound. The new upper bound controls the contributions of long runs of the mean update by a centered change of two time units.
* **Projection and classification, Parts P and C.** For sufficiently large $k$, after $k$ random-order metric projections the worst expected average half-squared distance to the visited sets is of order $R^2\log^2(ek)/k$. This holds even for polyhedral cones defined by homogeneous inequalities, starting at distance $R$. A separate construction starts at zero and uses unit-margin classification with bounded features. In that example the initial distance is of order $\sqrt{k}$, and averaging over tasks gives the logarithmic loss relative to squared initial distance both for the within-task mean squared hinge and for the within-task maximum. The logarithm-free bound fails.
* **General smooth interpolation, Parts S and J.** Near the upper stability threshold let $\tau=2/b-1$, $D=k\tau^2$, $L=1+\log(1+D)$ and $J=1+\log(1+D)/\log(2+L/\tau)$. For $0<\tau$ at most a sufficiently small absolute constant, the worst expected loss and mean squared gradient norm after $k$ updates have respective orders
  \[
     \beta R^2\min\{1,L^2J/D\},\qquad
     \beta^2 R^2\min\{1,L^2/D\}.
  \]
  In particular the sharp inverse power of $\delta$ in a uniform last-iterate bound of order $1/k$ up to powers of logarithms is two. The example at $k$ of order $\delta^{-2}$ already forces this power. The joint lower bound in J also captures the logarithms at longer horizons.

The last two comparisons cover one uniform permutation, its prefixes, and i.i.d. sampling. The proofs distinguish the mean over observed tasks from risk on the population. Exchangeability alone suffices for the upper bounds on the observed mean. The lower bounds use a sufficiently large population for i.i.d. sampling. The lower examples for the two projection models differ. In particular a unit-margin feasible set cannot contain zero.

## Relation to the question

[Schliserman and Koren](https://arxiv.org/pdf/2610.25469v1#page=3) asked for the dependence on time and stepsize. [Zhong and Zhou](https://arxiv.org/pdf/2611.14811v2#page=3) proved upper bounds used here and [resolved the smooth logarithm question at the greedy step](https://arxiv.org/pdf/2611.14811v2#page=4). We use their [omitted-update argument](https://arxiv.org/pdf/2611.14811v2#page=29) and the smooth interpolation criterion they credit to Taylor and coauthors. Their interpolation construction, in particular the history representation of [Appendix A](https://arxiv.org/pdf/2611.14811v2#page=28), is a starting point for Parts P, S and J. Those results and the [first FrontierRL submission](https://github.com/synth-laboratories/rl/blob/321c5b2473164c3accfc85252b01558ffc9ea42b/solutions/FRL-809/v1/manuscript.md) have separate credits. Human review of this submission is pending and priority is unestablished.

The five parts number equations and sections separately. A letter before an equation number points to another part. Here and below all logarithms are natural unless the base is given. In parts describing a projection, the state after $k$ updates is the last iterate. In Q, $T=k+1$. The [formal scope](review/scope.md) identifies the finite comparisons checked in Lean and the analytic steps in the paper.

## Q. The sharp stability exponent for interpolating quadratic SGD

This part addresses the stepsize question for general, possibly noncommuting quadratic losses. Let $x_{t+1}=x_t-\eta H_t(x_t-x^\star)$ in finite-dimensional real Euclidean space, where the $H_t$ are independent with a common law on symmetric matrices $0\preceq H_t\preceq\beta I$. Put
\[
 b=\eta\beta\in(0,2),\qquad\delta=2-b,\qquad R=\|x_1-x^\star\|,
 \qquad v_t=\tfrac12\mathbb E\langle x_t-x^\star,H_t(x_t-x^\star)\rangle .
\]
Here $x_1$ is deterministic. Time $T$ means the output after $T-1$ updates.

**Theorem.** For every $T\ge1$,
\[
 v_T\le \min\left\{\frac{\beta R^2}{2},
                   \frac{17R^2}{2\eta\,\delta^{3/2}T}\right\}.        \tag{1}
\]
Thus the exact power of inverse distance to the stability threshold in the dimension-free quadratic $1/T$ bound is $3/2$. In fact, for $0<\delta\le1/16$, the supremum over finite-dimensional instances is
\[
 \Theta\left(R^2\min\left\{\beta,\frac{1}{\eta\,\delta^{3/2}T}\right\}\right).
                                                                    \tag{2}
\]
The lower comparison in (2) uses the matching-Laplacian trees of [FRL-809 v1, Theorem A3, parts 2 and 3](https://github.com/synth-laboratories/rl/blob/321c5b2473164c3accfc85252b01558ffc9ea42b/solutions/FRL-809/v1/manuscript.md), including their finite-horizon plateau. Dimension and sampling law may depend on $T$ and $\delta$. The upper comparison is the new part. It also yields a matching order for the second moment of the stochastic gradient on this class after multiplication by $\beta$, since $H_t^2\preceq\beta H_t$ and the tree models in those two parts have $H_t^2=\beta H_t$.

[Schliserman and Koren, Theorem 2](https://arxiv.org/pdf/2610.25469v1#page=11) gave the $1/T$ rate above the greedy step with a third inverse power of $\delta$. The first submission reduced that power to two, and to one under commutation. It also showed that the decrease in expected squared distance can be of constant order at $T$ of order $1/\delta$. Dividing a sharp bound on that decrease by $\delta$ can therefore overestimate the risk. We estimate risk directly by resolving the times between centered random updates. The conditional contributions are squared norms of vectors. One cannot generally regard the times as a sum of independent geometric variables.

### 1. An expansion with a distinguished last observation

Use the scaled random Hessian $G=\eta H_t$, its mean $A=\mathbb E G$, the symmetric mean update $M=I-A$ and $u=x_1-x^\star$. On symmetric matrices define
\[
 \mathcal R(B)=\mathbb E[(G-A)B(G-A)],\qquad
 \mathcal T(B)=M B M+\mathcal R(B)=\mathbb E[(I-G)B(I-G)] .
\]
Both maps preserve the positive semidefinite order. We have
\[
 \mathcal R(I)=\mathbb E G^2-A^2\preceq b A,\qquad
 I-\mathcal T(I)=2A-\mathbb E G^2\succeq\delta A.                 \tag{3}
\]
Consequently $\mathcal T^j(I)\preceq I$ and
\[
 \sum_{j\ge0}\mathcal T^j(A)\preceq I/\delta,\qquad
 I+\sum_{j\ge0}\mathcal T^j(\mathcal R(I))\preceq(2/\delta)I .      \tag{4}
\]
The sums are monotone and bounded by telescoping. Independence gives $2\eta v_T=\langle u,\mathcal T^{T-1}(A)u\rangle$.

Choose finitely many matrices $C_i$ with $\mathcal R(B)=\sum_i C_i^\top B C_i$. For a finite law take the centered matrices times the square roots of their probabilities. In general, factor the covariance matrix of the vectorized entries of $G$ into a sum of outer products and reshape each vector into a matrix. Include two more matrices
\[
 Y=(\delta A)^{1/2},\qquad Z=(I-\mathcal T(I)-\delta A)^{1/2}.
\]
Call the $C_i$ continuing labels and $Y,Z$ terminal labels. Count labels separately even when two matrices coincide. The essential completeness relation, with $V$ ranging over all labels, is
\[
 \sum_V V^\top V=I-M^2.                                         \tag{5}
\]

A block $(V,k)$ of length $k\ge1$ has matrix $B_{V,k}=V M^{k-1}$. A word is a sequence of blocks applied from first to last, with continuing labels until a terminal label is used. Write $r(w)$ for its number of blocks, $|w|=\sum_i k_i$ for its time, and $z_w$ for the resulting vector starting from $u$. An unfinished word has only continuing labels and includes the empty word. A completed word ends in $Y$ or $Z$.

Let $\mathcal Y_T$ be the completed words of time $T$ ending in $Y$. Expanding $\mathcal T$ in its mean and centered parts and grouping each run of $M$ with the following label gives
\[
 p_T=\sum_{w\in\mathcal Y_T}\|z_w\|^2
     =\delta\langle u,\mathcal T^{T-1}(A)u\rangle
     =2\eta\delta v_T .                                           \tag{6}
\]
Three budgets will be useful. First, $\sum_T p_T\le R^2$ by (4). Second, the sum of squared norms over all unfinished words is
\[
 U=\sum_{w\ {\rm unfinished}}\|z_w\|^2
   =R^2+\sum_{j\ge0}\langle u,\mathcal T^j(\mathcal R(I))u\rangle
   \le (2/\delta)R^2 .                                           \tag{7}
\]
Indeed each nonempty unfinished word ends in a centered update preceded by $j$ ordinary positions. Third, **at one time**,
\[
 \sum_{w\in\mathcal Y_T} r(w)\|z_w\|^2\le 2bR^2.                  \tag{8}
\]
To see this, charge one for the terminal block, costing $p_T\le\delta b R^2$. Mark each of the earlier centered updates once. The remaining cost is
\[
 \delta\sum_{j=0}^{T-2}
 \langle u,\mathcal T^j(\mathcal R(\mathcal T^{T-2-j}(A)))u\rangle
 \le \delta b\,(U-R^2)
\]
by $\mathcal T^i(A)\preceq b I$. This proves (8), including $T=1$.

### 2. A centered change of waiting time

Fix any integer $K\ge1$ and write $a_k=(k-K)_+$ for $k\ge0$. Alongside each block use the matrix
\[
 D_{V,k}=a_k B_{V,k}-a_{k+1} B_{V,k+2}.
\]
The three identities or inequalities needed below are
\[
 \sum_{V,k}B_{V,k}^\top B_{V,k}\preceq I,\qquad
 \sum_{V,k}B_{V,k}^\top D_{V,k}=0,\qquad
 \sum_{V,k}D_{V,k}^\top D_{V,k}\preceq I.                        \tag{9}
\]
We sum over **all** labels in each expression, including the extra terminal label $Z$. This is why the centered term vanishes even when no individual label commutes with $M$.

By (5), doing the label sum first reduces the calculations to a single eigenvalue $m$ of $M$. Write $q=m^2\in[0,1]$. For $q=1$ all three sums vanish on that eigenspace. For $q<1$ the weights $(1-q)q^{k-1}$ sum to one. The coefficient $a_k-q a_{k+1}$ vanishes for $k<K$. At $k=K+j$ for $j\ge0$ it equals $(1-q)j-q$. With respect to the geometric probabilities $(1-q)q^j$, this has mean zero and second moment $q$, by twice differentiating the geometric series or by direct summation. Including the factor $q^{K-1}$ gives zero and $q^K$. The case $q=0$ follows by direct substitution. The two-place shift in $D_{V,k}$ treats negative and positive eigenvalues together.

For every word define $y_w$ by summing the products with exactly one block $B$ replaced by its $D$. Equivalently $y_{\varnothing}=0$ and
\[
 (z_{w(V,k)},y_{w(V,k)})=(B_{V,k}z_w,\ B_{V,k}y_w+D_{V,k}z_w).
\]
Thus by (9), $\sum_{V,k}\|y_{w(V,k)}\|^2\le\|y_w\|^2+\|z_w\|^2$ for every unfinished word. Summing through any finite number of block levels cancels the intermediate $\|y_w\|^2$. Discard the nonnegative unfinished boundary term and increase the depth. By (7),
\[
 \sum_{w\ {\rm completed}}\|y_w\|^2\le U\le(2/\delta)R^2.           \tag{10}
\]
All sums of squares are nonnegative, and the mixed terms in the one-block calculation are absolutely summable by Cauchy–Schwarz. No choice of a common eigenbasis for the random updates occurs.

### 3. From an energy bound to one time slice

For $w\in\mathcal Y_t$ let $w+2e_i$ lengthen block $i$ by two without changing any label. The product rule in Section 2 gives
\[
 y_w=\sum_{i=1}^{r(w)}\big(a_{k_i}z_w-a_{k_i+1}z_{w+2e_i}\big).
\]
Define the nonnegative quantities
\[
 P_t(K)=\sum_{w\in\mathcal Y_t}\sum_i a_{k_i-1}\|z_w\|^2,\qquad
 E_t(K)=\sum_{w\in\mathcal Y_t}\sum_i {\bf1}_{k_i=K}\|z_w\|^2 .
\]
Use $2\langle v,v'\rangle\le\|v\|^2+\|v'\|^2$ in the expression for $2\langle z_w,y_w\rangle$. Since $2a_k-a_{k+1}=a_{k-1}-{\bf1}_{k=K}$ for $k\ge1$, summing gives
\[
 P_t(K)-P_{t+2}(K)
 \le 2\sum_{w\in\mathcal Y_t}\langle z_w,y_w\rangle + E_t(K).        \tag{11}
\]
In the shifted sum the marked pair $(w,i)$ maps bijectively to a word of time $t+2$ with a marked length $k'_i\ge3$. The coefficient becomes $a_{k'_i-1}$, which vanishes at the missing lengths one and two. This justifies the full $P_{t+2}$ even at the ends of the range.

Sum (11) over $t=T,T+2,\ldots$. There is a subsequence on this parity with $P_t(K)\to0$, since $P_t(K)\le t p_t$ and $\sum_t p_t<\infty$ while the parity harmonic series diverges. The inner products are absolutely summable by (10) and (6). We obtain
\[
 P_T(K)\le 2\sqrt{2/\delta}\,R^2+\sum_{t\ge1} E_t(K).             \tag{12}
\]
The integer $K$ removes a short initial part of each block. We now choose it to bound the cost of doing so. The total charge over **all** cutoffs satisfies
\[
 \sum_{K\ge1}\sum_{t\ge1} E_t(K)
 =\sum_{t\ge1}\sum_{w\in\mathcal Y_t} r(w)\|z_w\|^2\le U.           \tag{13}
\]
Indeed the mass of all completed descendants ending in $Y$ of an unfinished prefix $w$ is at most $\|z_w\|^2$, by the first bound of (9) and recursion. Each completed word has exactly $r(w)$ proper block prefixes, including the empty one. This proves (13). It is essential here to sum over prefixes, since simply summing the fixed-time estimate (8) would diverge.

Set $L=\lceil\delta^{-1/2}\rceil$. Some $1\le K\le L$ has $\sum_t E_t(K)\le U/L$. In each block, $k-a_{k-1}\le K+1$, so (8), (12) and (13) imply
\[
 \begin{split}
 T p_T
 &\le P_T(K)+(K+1)\sum_{w\in\mathcal Y_T}r(w)\|z_w\|^2\\
 &\le \left(2\sqrt{2/\delta}+\frac{2}{\delta L}+2b(L+1)\right) R^2
 \le \frac{17}{\sqrt\delta}\,R^2.                               \tag{14}
 \end{split}
\]
For $\delta\le1$, $L+1\le3/\sqrt\delta$ and $b\le2$. For $\delta>1$, $L=1$ and $b<1$. Together with (6) and the nonexpansiveness of each original update this proves (1).

### 4. What the estimate uses

The same proof works with any finite set of continuing matrices, a symmetric mean matrix and an observation for which (3)–(5) hold. More precisely, the waiting-time calculation gives, for any integer $L\ge1$,
\[
 T p_T\le 2R\sqrt U+\frac{U}{L}
            +(L+1)\sum_{w\in\mathcal Y_T}r(w)\|z_w\|^2 .
\]
It only needs (5) and finite $U$. A defect in (5) may be filled by a further terminal matrix. The gain comes from the square root of the total squared mass at all unfinished prefixes. The marked-block bound at a **fixed** time is separately needed to charge the discarded lengths.

This proof does not handle nonlinear iterations, dependent sampling or a varying stepsize. For general smooth interpolating losses the logarithm-free statement at the greedy step already fails by [Zhong and Zhou](https://arxiv.org/pdf/2611.14811v2#page=4). Exact convex projections and the sharp near-threshold exponent for general smooth losses require separate arguments. The quadratic result does not settle those questions.

## P. Sharp worst-case forgetting for random-order convex projections

This part gives the lower bound matching the squared-logarithm estimate for exact random projections. It also covers the sequential max-margin projection rule from zero, with bounded features. We build on [Zhong and Zhou, Appendix A](https://arxiv.org/pdf/2611.14811v2#page=28). Smooth interpolation allows an adjustable scalar at each history. To prescribe projections the supporting inequalities must hold with all those scalars zero. We construct actual coordinates that achieve this, including at arbitrarily close times in both directions.

### 1. Statement

For every sufficiently large $k$ and every $n\ge k$ there are $n$ nonempty closed convex polyhedra $C_1,\ldots,C_n$ in a common finite-dimensional Euclidean space, containing a common $x^\star$ with $\|x^\star\|^2\le C k$. Start at $x_0=0$. For **every** ordered list of distinct tasks $i_1,\ldots,i_k$, set $x_t=P_{C_{i_t}}x_{t-1}$. Then
\[
 \operatorname{dist}(x_k,C_i)^2\ \ge\ c(\log k)^2
 \quad\text{for every } i\notin\{i_1,i_k\}.                       \tag{1}
\]
The constants $C,c>0$ are universal. In particular the mean half-squared distance on the $k$ observed tasks is at least $c'\|x^\star\|^2(\log k)^2/k$. The same is true of the mean over all $n$ tasks. Taking $n\ge k^2$ gives the lower bounds in expectation for i.i.d. uniform sampling as well, since the first $k$ draws are distinct with probability at least half. A single uniform random permutation and its partial passes of the specified length need no conditioning. The instance may depend on the evaluation horizon.

Each $C_i$ can be written as $\{x:\langle a,x\rangle\ge1\ \text{for all }a\in S_i\}$ for a finite data set with $\|a\|\le1$. The mean squared hinge over $S_i$ at $x_k$ is at least $c''(\log k)^2$ for the same indices in (1). Signed features incorporate labels. Immediately after a task projection all its hinges vanish, so this also bounds forgetting from below. These are polyhedra defined by unit margins. They need not be cones through zero.

For squared-distance risk, rescaling by a common factor permits any positive prescribed radius. Combining (1) with [Schliserman and Koren, Appendix A, Corollaries 1 and 3](https://arxiv.org/pdf/2610.25469v1#page=18), the dimension-free worst-case order of the expected forgetting on independent identically distributed tasks, with $\|x_0-x^\star\|\le R$, is
\[
                 \Theta\!\left(R^2\frac{\log^2(ek)}{k}\right).        \tag{2}
\]
The same order holds for the half-squared distance to a fresh task.

The forgetting upper bound actually holds under **any exchangeable law** on $k$ tasks sharing the same feasible point. Fix a realized list of $k$ sets, possibly with repetitions, assign one index per occurrence and independently permute those indices uniformly. For $f_i=\operatorname{dist}(\cdot,C_i)^2/2$ one has $\|\nabla f_i\|^2=2f_i$. The bound for $G$ in [Zhong and Zhou, Corollary 2.2](https://arxiv.org/pdf/2611.14811v2#page=3) applied with population size and pass length both $k$ gives the claimed order for the average on this list. The unconditional law is unchanged by the extra permutation. This also gives the upper half of (2) for a partial or full pass through a uniformly permuted fixed population. For fresh population risk in a partial pass, use the same corollary directly with the original population size.

The projection update is exactly a unit gradient step on the 1-smooth half-squared-distance loss. For unit-bounded features the squared hinge is bounded by squared distance to the feasible set by Cauchy–Schwarz at the projection. The classification lower example has radius of order $\sqrt k$ and a matching ratio of loss to radius squared. Arbitrary rescaling of features is not implicit in this last assertion.

### 2. History comparisons

Put $T=k-1$, $r_0=\lfloor T^{4/5}\rfloor$, $N=T+r_0$, $L=\log N$, $M=N^{0.85}$. Histories $w$ are lists of distinct letters from $[n]$, of length at most $T$. We reserve the first actual task for initialization. Write $w^-$ for the history with the last letter removed. For histories $w,v$ put
\[
 r=N-|w|,\quad s=N-|v|,\quad x=\log(N/r),\quad y=\log(N/s),
 \qquad u=|y-x|,\qquad m(u)=\min(1,u).
\]
We construct finite-dimensional vectors $y_w$ including $y_\varnothing$. An unsubscripted $y$ denotes the scalar time. With $g_w=y_{w^-}-y_w$, our requirement is
\[
 \langle g_w,y_v-y_w\rangle\le0
       \quad\text{if }w,v\text{ end in the same letter}.            \tag{3}
\]
Call the left side the comparison and $\langle g_w,y_w\rangle$ the self product. Both add over orthogonal components. For a component scaled by $\sqrt\sigma$ they are multiplied by $\sigma$.

A comparison with $s<r$ is forward, and one with $s>r$ backward. All constants are independent of $n,N$ and the histories, once the fixed construction parameters are chosen. The letter $C$ in estimates may change. A negligible error below is bounded by $o(1/L)m(u)$ uniformly, in particular zero at equal times. All free constants will be fixed before taking $N$ large.

The essential steps are as follows.

* Age profiles implement a signed comparison that is large in one direction but has vanishing first derivative at equal times. Coupling a profile to the last sample will produce the final squared error of order $L^2$.
* The rotating vectors of Zhong and Zhou supply a quadratic gain for nearby times. Their angular interactions cancel with those of other age profiles. We absorb the cost of changing the amplitudes with a second application of the first step.
* Changes of radius and a path with negative correlations produce two more scalar differences. Constant-height profiles pay for these differences to first order, and a pair with opposite widths supplies a bounded gain farther forward in time.
* A scalar with a matching latest-sample vector controls the supporting-plane offsets. Two initialization steps then implement the construction by actual projections starting at zero.

### 3. Age profiles

Adjoin $N$ dummy labels. At depth $t$ the real labels already used have ages $0,\ldots,t-1$, newest first, and the dummies have ages $t,\ldots,t+N-1$ in fixed order. Unused real labels have entry zero. A latest-sample vector of amplitude $a(x)$ has a single nonzero entry $a(x)$ at age zero. For histories with the same last letter its comparison is exactly $-a(x)(a(y)-a(x))$, and its self product is $-a(x)^2$.

Here is a useful version of the profile comparison in [Zhong and Zhou, Lemma A.3](https://arxiv.org/pdf/2611.14811v2#page=32). Each profile has finitely many nonnegative heights $P_i(x)$ and widths $w_i(x)$ such that
\[
 N^{0.23}\le w_i\le N^{0.25},\quad 0\le P_i\le L^C,\qquad
 |P_i(x)-P_i(y)|+|\log(w_i(x)/w_i(y))|
     \le L^C\min(1,|r-s|/r_0).                                   \tag{4}
\]
We allow $O(L)$ profiles, with a bounded number of entries per profile. In a separate copy of the age coordinates for each, take value
\[
 b_x(j)=\sum_i P_i(x)Q(w_i(x))^j+\tau Q(W_*)^j,\qquad
 Q(w)=1-1/w,\quad \tau=N^{-0.23},\quad W_*=N^{0.26}
\]
at age $j$. Set $a(x)=\sum_i P_i(x)$ and
\[
 C(x,y)=-\sum_{i,j}P_i(x)P_j(y)\frac{w_i(x)}{w_i(x)+w_j(y)}.
\]
The comparison is at most $C(x,y)-C(x,x)$ up to a negligible error, where $C(x,x)=-a(x)^2/2$. Its self product is $-a(x)^2/2+o(1)$, and squared step size is $a(x)^2+o(1)$. The errors may be summed over all the profiles. At any fixed depth, the absolute inner product of the step with an arbitrary state of that depth is $O(a(x)^2)+o(1)$ with the same summability.

**Proof.** Put $x'=\log(N/(r+1))$. At the last label the step is $-b_x(0)$, and at old ages $j\ge1$ it is $d_j=b_{x'}(j-1)-b_x(j)$. The $d_j$ are decreasing and nonnegative. In fact replacing $x'$ by $x$ gives a decrease at least $\tau W_*^{-2}Q(W_*)^{j-1}$ from $j$ to $j+1$. The change in either term is bounded by $L^C Q(W_*)^{j-1}/r_0$ by (4) and the logarithmic width derivative of a geometric power. The latter derivative is bounded by $C Q(W_*)^j$ since $w_i/W_*\to0$ uniformly. The lower bound wins because $0.23+2(0.26)<0.8$. The limit at infinity is zero.

Rearrangement against the other profile now pairs ages in order outside the common last label. The self product is already aligned. All ages through $N-1$ occur. Extending the sums to infinity costs at most $N^C e^{-cN^{0.74}}$, with zero error in the comparison when $x=y$. Replacing $x'$ by $x$ in the old steps costs at most $L^C(W_*/r_0)\min(1,|s-r|/r_0)$ in the comparison. This follows by summing the geometric envelope and using (4) on the subtracted profile difference. The resulting full cross coefficient for widths $a,b$ is $-a/(a+b-1)$, by geometric summation including age zero. Replacing it by $-a/(a+b)$ costs $O(N^{-0.23})$, also for its derivative in $\log b$. Dropping the common extra profile term costs $O(L^C\tau)$ with the same difference estimate. Thus the total comparison error is bounded by
\[
 L^C\left(W_*/r_0+N^{-0.23}+\tau\right)\min(1,|s-r|/r_0)
\]
plus the tail. It is negligible since $|s-r|\le Nm(u)$, $N/r_0=O(N^{0.2})$ and unequal integer times have $u\ge1/N$. The same computation without differencing gives the self formula. For the norm and arbitrary inner product use $\sum_j d_j\le a(x)+\tau+O(L^CW_*/r_0)$ for $j\ge1$ and $\max d_j=O(L^CN^{-0.23})$. Initial squared norms summed over the profiles are $o(N)$ by geometric summation. This proves the comparison rules.

A single term of constant height $\sqrt h$ and width $w(x)$ thus contributes, up to the comparison error, at most
\[
                \frac h2\tanh\!\left(\frac{\log w(y)-\log w(x)}2\right).
                                                                    \tag{5}
\]

#### A cancellation for a growing amplitude

Suppose a component or sum of components has the term
$-\lambda^2 z(z'-z)$ in its comparison, where $z=z(x)\ge1$ and $z'=z(y)\ge1$. Introduce a single additional age profile with height $\lambda z^{3/4}$ and width
\[
          W(z)=N^{0.235} z^{3/2}\exp(8(\sqrt z-1)).
\]
We will only use nondecreasing 1-Lipschitz $z\le1+L$, so (4) holds. The combined term, up to the negligible error, is bounded above by $\lambda^2 F(z,z')$, where
\[
 F(a,b)=-a(b-a)+a^{3/2}/2-\frac{(ab)^{3/4}}{1+W(b)/W(a)} .
\]
For $a,b\ge1$ and $v=|b-a|$,
\[
 F(a,b)\le
 \begin{cases}
 C\min(1,v^2),&b\ge a,\\
 C(v^2+v^3),&b<a .
 \end{cases}                                                       \tag{6}
\]
Write $d=\sqrt b-\sqrt a$ and $l=(3/4)\log(b/a)$. Then
\[
 F(a,b)=a^{3/2}\left[\tfrac12(1-e^{-4d}\operatorname{sech}(4d+l))
                         -2d-d^2/\sqrt a\right].
\]
Here $\operatorname{sech}(z)=1/\cosh z$. For $d\ge1$ the expression is negative. For $|d|\le1$, $|l|\le3|d|/\sqrt a$. Since $|(\operatorname{sech} z)'|\le |z|$, replacing $l$ by zero costs at most $Cd^2/\sqrt a$ inside the brackets. The first two terms then become $\tfrac12\tanh(4d)-2d$, of absolute value at most $C|d|^3$ and at most $-c d^3$ for $0\le d\le1$, by integrating $\tanh^2$. Thus in the forward case $F\le C(\sqrt a d)^2-c(\sqrt a d)^3$, which gives (6) since $\sqrt a |d|\le v$. In the backward case with $|d|\le1$ use the absolute value estimate. For $d<-1$ we have $v\ge\sqrt a$ and $F\le av+a^{3/2}/2$. This proves (6).

### 4. Two background comparisons

Use the coordinates $U_w$ of [Zhong and Zhou, Lemma A.5 and its proof, pages 35–38](https://arxiv.org/pdf/2611.14811v2#page=35), without any change to their scale. Their parameters $r_0,N,L$ are the ones above at $\kappa=4/5$. They prove for histories ending in the same letter that
\[
 \langle U_{w^-}-U_w,U_v-U_w\rangle
 \le -c_g\min(1,u)/L,\qquad c_g=2^{-24}.                          \tag{7}
\]
They also give squared initial norm $O(N)$ and step norm $O(1)$. This use of their result is independent of the interpolation lemma that constructs their final losses.

We need a bound on arbitrary inner products of a step with a state, including histories that end in different letters. Their displayed construction gives
\[
 |\langle U_{w^-}-U_w,U_v\rangle|\le C_U.                         \tag{8}
\]
Indeed, before scaling, at each dyadic scale $a$ their first vector in (A.20) has entries at most eight in absolute value and step with bounded $\ell_1$ norm by (A.21), including the newly added index. Their second vector has norm at most $2\sqrt a$ by (A.25), with step norm $O(1/\sqrt a)$ by the norm calculation after (A.26). The common squared scaling is $2^{-8}/L$ over $O(L)$ scales. These estimates hold for the empty history where applicable. The construction is finite-dimensional for every finite $n,T$.

#### Long backward comparisons

Use the idea of [Zhong and Zhou, Section A.3.3](https://arxiv.org/pdf/2611.14811v2#page=38), here without any clipping of the remaining time. Take a Gram matrix with unit diagonal on integer points from zero to $\lceil\log N\rceil$, with entries $-q_0^{|i-j|}/16$ for $i\ne j$, $q_0=4/5$. It is positive definite because the off-diagonal absolute row sums are at most $1/2$. Interpolate the corresponding vectors linearly to get a bounded Lipschitz path $\mathcal V(t)$ on $[0,\log N]$. For $t'\ge t+2$ the inner product $\langle \mathcal V(t),\mathcal V(t')\rangle$ is at most $-cq_0^{t'-t}$ and is nonincreasing in $t$ with $t'$ fixed as long as the two interpolations use disjoint ordered indices.

Add the vector $H_r=\sqrt{\gamma r/L}\,\mathcal V(\log r)$ with $\gamma>0$ small. Its increment has norm $O(\sqrt{\gamma/(rL)})$, its self product has absolute value $O(\gamma/L)$, and
\[
 \langle H_{r+1}-H_r,H_s-H_r\rangle
 \le
 \begin{cases}
 C_H\gamma\min(1,u)/L,&s\le r\ \text{or }u\le3,\\
 (\gamma/L)(C_H-c_H e^{u/4}),&s>r,\ u\ge3 .
 \end{cases}                                                      \tag{9}
\]
The first estimate follows by Lipschitz continuity and $\sqrt{s/r}\le e^{3/2}$ in the relevant range. For the second, increasing the first log argument to $\log(r+1)$ cannot increase the negative inner product. The change in the prefactor alone contributes at most $-c(\gamma/L)\sqrt{s/r}\,q_0^u$. Here $1/2+\log q_0>1/4$. This proves (9).

We will use (7) and (9) to cover errors of order $m(u)/L$ and, backward, any fixed polynomial in $u$ divided by $L$. The larger terms near the end require the components below.

### 5. Rotations at the late time scales

Define
\[
 p(r)=\frac{1}{1+(L-1)(r/M)^{1/8}},\qquad p_r=p(r).
\]
It is increasing in log time with logarithmic derivative between zero and $1/8$, and $p_r\le1/L$ for $r\ge M$. For all $r\le N^{0.82}$ it is at least $1/2$ once $N$ is sufficiently large. Use
\[
 z_0(x)=\min(1+x,0.04 L),\quad
 \mu_r=z_0(x)/(0.04 L),\quad
 \chi_r=\left[(x-0.07L)/(0.03 L)\right]_{[0,1]},\quad
 z_1(x)=1+(x-0.18L)_+,
\]
where brackets clip to the indicated interval. In particular $0\le\chi\le\mu\le1$, and $\mu=1$ by the time $\chi$ changes. The last clock $z_1$ grows for a time of order $L$ before the horizon. We henceforth describe a group of coordinates **before** a common scaling by $\sqrt\sigma$ in Section 8.

We use the rotation and skew cancellation of [Zhong and Zhou, Section A.5](https://arxiv.org/pdf/2611.14811v2#page=41), giving details for the modified clocks and the comparisons needed without scalar interpolation values. Take the dyadic numbers $j$ from $2^{\lfloor\log_2 r_0\rfloor}$ to $2^{\lfloor\log_2 M\rfloor}$ inclusive. Choose $0<\omega\le1$ and $0<\varepsilon\le1/10$. Let $b$ be the continuous piecewise linear function which is one on $[1,2]$, zero outside $[1/2,3]$, and linear on each remaining interval. Put
\[
 \phi(v)=1-\varepsilon\int_v^\infty b(a)\,da,\quad
 f_j(r)=\chi_r\phi(r/j),\quad
 n(\theta)=(\cos\theta,\sin\theta),\quad \theta_j(r)=\omega r/j .
\]
We have $1/2\le\phi\le1$. Add, separately for each $j$, a planar vector
$Y_j(r)=\sqrt{jp_j}\,f_j(r)n(\theta_j(r))$ and an age profile with four terms. Its widths are $N^{0.235}w_i$, $w=(1,3,9,27)$. For $e=(1,1,1,1)^\top$ take
\[
 U=(25,0,-78,53)^\top/25,\qquad
 V=-\frac{125}{13}(0,25,-53,28)^\top/25.
\]
The four heights are the entries of
\[
 P_j(r)=\sqrt{p_j}\big[32\mu_r e+
  \sqrt\omega f_j(r)(U\cos\theta_j(r)+V\sin\theta_j(r))\big].         \tag{10}
\]
They are nonnegative since $\|U\|_\infty+\|V\|_\infty<32$. Their sum is $a_j(r)=128\sqrt{p_j}\mu_r$, and (4) holds, using $j\ge r_0/2$. For $J_{il}=1/2-w_i/(w_i+w_l)$, direct rational computation gives $e^\top U=e^\top V=e^\top JU=e^\top JV=0$ and $U^\top J V=-1$. Thus the ideal age comparison is
\[
 -\tfrac12 a_j(r)(a_j(s)-a_j(r))
           -\omega p_j f_j(r)f_j(s)\sin(\omega(s-r)/j).              \tag{11}
\]
The sum of the first terms is $-\lambda_0^2 z_0(x)(z_0(y)-z_0(x))$ with
$\lambda_0^2=128^2\sum_j p_j/[2(0.04L)^2]=O(1/L)$.
Include its compensating profile from Section 3. The upper cost left by (6) is at most
$C m(u)/L$ forward and $C(u^2+u^3)/L$ backward. The sine terms in (11) cancel the angular contribution of the planes.

Here are the precise remaining estimates. Write $d_j=\omega(s-r)/j$ and define
\[
 R_j=\varepsilon p_j b(r/j)\big(\chi_s\phi(s/j)\cos d_j-\phi(r/j)\big),
 \qquad
 E_{\rm rot}(x)=\varepsilon^2\sum_j p_j\int_{r/j}^\infty b(v)^2\,dv .
\]
The upper comparison after the cancellation is $\sum_j R_j$, in addition to the stated early clock cost, an error $C m(u)/L$ and negligible errors. To check this, expand the step of the plane at $r$. The angular derivative gives exactly the opposite sine term. The radial derivative of $\phi$ gives $R_j$ because $\chi_r=1$ on its support. The second-order errors after multiplication by the state difference sum to at most
$C\sum_j j^{-1}\min(1,|s-r|/j)=O(N/r_0^2)m(u)$.
This uses the Lipschitz derivative of $\phi$ and the trigonometric functions. For the piecewise linear ramp $\chi$ keep its increment exact, taking the product with the direction at $r$. The mixed error has the same preceding bound. When $\chi$ changes, $r\gtrsim N^{0.90}$ and this remaining comparison is bounded in absolute value by
\[
 \frac{C}{Lr}\sum_j j\left(|f_j(s)-f_j(r)|+
                              \min(1,|s-r|^2/j^2)\right).
\]
It is $O(m(u)/L)$ by $\sum j=O(M)$ for $u\ge1$, and for $u<1$ by $|f_j(s)-f_j(r)|\le C u/L$ and $\sum_j j\min(1,h^2/j^2)\le C h$ for $h=|s-r|$. The latter follows by splitting the geometric sums at $h$. The planes have step norms $O(j^{-1/2})$ and state norms $O(\sqrt j)$.

For a fixed $D\ge4$ choose $\omega=e^{-D}/4$ and write
$\Delta E_{\rm rot}=E_{\rm rot}(y)-E_{\rm rot}(x)$. Choosing $\varepsilon$ sufficiently small in terms of $D$ gives
\[
\begin{array}{ll}
 \sum_j R_j\le0 & (s<r),\\
 \sum_j R_j+\Delta E_{\rm rot}\le C\varepsilon^2 p_r &(s>r),\\
 \sum_j R_j+\Delta E_{\rm rot}\le -c_D\varepsilon p_r u^2
                      &(r\le M,\ u\le D),\\
 \sum_j R_j+\Delta E_{\rm rot}\le C_D\varepsilon^2 p_r u^2
                      &(r>M,\ u\le D).
\end{array}                                                         \tag{12}
\]
The first follows from monotonicity of $\phi$. For the others, replacing $\chi_s\cos d_j$ by one gives an upper bound, with $\chi_s=1$ on active scales for $u\le D$. With this replacement, the term plus its scalar difference is exactly
$\varepsilon^2 p_j\int_{r/j}^{s/j} b(v)(b(r/j)-b(v))\,dv$.
For $s>r$ it can be positive only on scales with $r/3\le j\le2r$, of which there are boundedly many with $p_j\le C p_r$. For $u\le D$, either direction, only boundedly many scales depending on $D$ can contribute. The absolute integral is at most $C_Du^2$ by Lipschitz continuity, and $p_j\le C_Dp_r$ there. If $r\le M$ there is an available $j$ with $1\le r/j<2$. At that scale $p_j\ge p_r$, $|d_j|\le1$, $|d_j|\ge\omega e^{-D}u$. Restoring the cosine saves at least $c_D\varepsilon p_r u^2$. Shrinking $\varepsilon$ gives (12).

### 6. Controlling both directions of comparison

#### A smooth path

Use a second, smoother version of the path in (9). Set
$\overline V(t)=\int_0^1 \mathcal V(t+a)\,da$, extending the finite Gram construction by two indices. This is a bounded $C^{1,1}$ path since its derivative is $\mathcal V(t+1)-\mathcal V(t)$. Its inner products at separation at least three satisfy the same negative correlation and monotonicity bounds, with a different constant. As in [Zhong and Zhou, Appendix A.4.2](https://arxiv.org/pdf/2611.14811v2#page=41), take
\[
 H(r)=\sqrt{\rho r p_r}\,\overline V(\log r),
 \qquad E_{\rm path}(x)=\int_r^N\|H'(v)\|^2\,dv,
 \qquad R_H=\langle H(r+1)-H(r),H(s)-H(r)\rangle.
\]
Here $\rho>0$ is a separate scale parameter. The correlation base remains $q_0=4/5$. This group of coordinates has
\[
\begin{array}{ll}
 R_H+\Delta E_{\rm path}\le C_D \rho p_r u^2+\text{negligible error}
                                                     &(u\le D),\\
 R_H\le C\rho p_r                                    &(s<r),\\
 R_H+\Delta E_{\rm path}\le \rho p_r(C-c e^{u/8})    &(s>r,\ u\ge4).
\end{array}                                                         \tag{13}
\]
Indeed the first and second derivative norms are bounded respectively by $C\sqrt{\rho p_r/r}$ and $C\sqrt{\rho p_r/r^3}$, the second almost everywhere. For nearby times replace the step by $H'(r)$ with an error at most $C_D \rho p_r m(u)/r$. The resulting sum in the first line is the integral from $r$ to $s$ of $\langle H'(r)-H'(v),H'(v)\rangle$. For the second line use the norm bounds and that $v p_v$ increases. For the third, the change of the prefactor is at least $c\sqrt{\rho p_r/r}$. Its product with the later-radius vector is negative under the separated correlation bound. Since $p_s\ge p_r e^{-u/8}$ and $1/2-1/16+\log(4/5)>1/8$, it contributes at most $-c\rho p_r e^{u/8}$. The self term costs at most $C\rho p_r$ and $\Delta E_{\rm path}\le0$ in this direction.

#### Realizing the scalar differences by profiles

Put $E=E_{\rm path}+E_{\rm rot}$, $J_{rs}=|\int_x^y p(Ne^{-v})\,dv|$. We will set $\rho=\varepsilon^{3/2}$. Then
\[
                 0\le E'(x)\le C_E\rho p_r.                       \tag{14}
\]
This follows for the path by the first derivative estimate and for the rotations by summing only those $j$ with $b(r/j)\ne0$. Pick $h=C_0\rho$ with $C_0$ an absolute constant large enough that $4C_E/C_0<0.001$. Add a constant-height profile as in (5), of squared height $h$ and width $N^{0.235}\exp(4(E(x)-E(0))/h)$. Denote its ideal comparison by $R_E$. By (5) and $|t-\tanh t|\le |t|^3/3$,
\[
\begin{array}{ll}
 |R_E-\Delta E|\le C\rho J_{rs}^3,&
 |R_E|\le C\rho\min(1,J_{rs}).
\end{array}                                                         \tag{15}
\]
In particular we may use the **raw** forward bounds in (12) and (13) without paying an unbounded change in $E$. This is one reason to use an actual profile for the correction.

We also need a negative forward comparison once the gap in times is large. Define $\tau_0(x)=10^{-3}\int_0^x p(Ne^{-v})^{1/3}\,dv$. Add two constant-height profiles, of squared heights $\alpha,2\alpha$ and widths $N^{0.235}\exp(\tau_0(x))$, $N^{0.235}\exp(-\tau_0(x)/2)$ respectively. Their total ideal comparison is
\[
 R_S=\frac{\alpha}{2}\big(\tanh(2t)-2\tanh t\big)
      =-\frac{\alpha\tanh^3 t}{1+\tanh^2 t},\qquad
 t=(\tau_0(y)-\tau_0(x))/4.                                       \tag{16}
\]
Thus, with absolute constants that may depend on $10^{-3}$,
\[
 R_S\le
 \begin{cases}
 -c_S\alpha\min(1,J_{rs}) & (s<r,\ u\ge1),\\
 0 & (s<r,\ u<1),\\
 C_S\alpha p_r u^3 & (s>r).
 \end{cases}
\]
For the first inequality, divide $[x,y]$ into intervals of lengths between $1/2$ and one. On each, $p$ varies by a factor at most $e^{1/8}$, so the cube of the integral of $p^{1/3}$ is at least a fixed multiple of the integral of $p$. Sum and use superadditivity of the cube. The backward inequality uses $p\le p_r$ throughout the interval. All the widths in this section satisfy (4).

#### The terminal growth

Add a latest-sample vector of amplitude $\sqrt\rho\,z_1(x)$ and its compensating profile from (6), with $\lambda=\sqrt\rho$. Denote their joint ideal comparison by $R_1$. If $z_1(y)\ne z_1(x)$ then $p$ is at least $1/2$ during the part of the interval where $z_1$ changes. Equations (3) and (6) use $x$ increasing in the direction of the updates. In particular
\[
\begin{array}{ll}
 R_1\le C\rho\min(1,J_{rs}) &(s<r,\ u\ge1),\\
 R_1\le C\rho p_r(u^2+u^3) &(s>r),\\
 R_1\le C_D\rho p_r u^2 &(u\le D).
\end{array}                                                         \tag{17}
\]
The first line uses $J_{rs}\ge|z_1(x)-z_1(y)|/2$. In the last line the two endpoint values of $p$ are comparable within a factor depending on $D$.

### 7. Choice of constants for the late coordinates

We give the order of choices to ensure there is no dependence on the horizon. Temporarily omit the early-clock cost and the $O(m(u)/L)$ error from the expansion of the planes, which we will pay separately. For the sum
\[
             R_*=\sum_j R_j+R_H+R_E+R_S+R_1
\]
we prove $R_*\le C m(u)/L$ up to negligible errors, with $C$ absolute after all choices.

For $s<r$ and $u\ge1$, (12) gives the nonpositive raw rotation bound, and (13) gives $C\rho p_r\le C\rho\min(1,J_{rs})$. Apply the absolute bound in (15) and the first line of (17). Choose $\alpha=A_0\rho$ with $A_0$ sufficiently large, independent of $\varepsilon,D$, so (16) pays the sum.

Next take $s>r$ and $u\ge D$. Combine $\Delta E$ with the rotation and path terms. Since $J_{rs}\le p_r u$ here, (12)–(17) give
\[
 R_*\le C\varepsilon^2 p_r+
       \rho p_r\big(C(1+A_0)(1+u^3)-c e^{u/8}\big).
\]
The constants in this line are independent of $D,\omega,\varepsilon$. Choose $D\ge4$ sufficiently large for this to be nonpositive, using $\varepsilon^2\le\rho$.

Finally set $\omega=e^{-D}/4$ and take $\varepsilon>0$ sufficiently small. For $u\le D$ we have $J_{rs}\le C_D p_r u$. In (13), (15), (16) and (17), the total possible positive remainder after assigning $\Delta E$ to the path and rotations is at most $C_D(1+A_0)\rho p_r u^2$ plus negligible errors. For $r\le M$ this is absorbed by the third line of (12), since $\rho/\varepsilon=\sqrt\varepsilon$. For $r>M$, the fourth line of (12) and $p_r\le1/L$ give the desired $C_D m(u)/L$ bound. This proves the assertion throughout. All terms vanish at equal times in the ideal estimates, and rearrangement gives the exact inequality there.

It follows from the plane expansion and the $z_0$ compensation in Section 5 that the whole group in Sections 5–7, before common scaling, has comparison at most
\[
 \frac{C}{L}\left(m(u)+{\mathbf1}_{s>r}(u^2+u^3)\right)
 \quad\text{up to negligible errors}.                           \tag{18}
\]
The raw costs and scalar differences have been used only to bound actual inner products. Every term in the construction is an ordinary Euclidean vector.

### 8. Offsets and verification of (3)

Let $Z_w$ be the sum of the two components of Section 4 and the components of Sections 5–7 scaled by $\sqrt\sigma$, $0<\sigma\le1$. The sums here and below are orthogonal. Denote its step by $D_w=Z_{w^-}-Z_w$. Its self product $B_r=\langle D_w,Z_w\rangle$ depends only on depth because all age entries occur with the same multiplicities, and the Gram construction in (8) is invariant under permutations of the real labels. Put
\[
                  S_r=\sqrt\sigma\,\big(z_0(x)/\sqrt L+z_1(x)\big).
\]
Uniformly in $\sigma\le1$ we have
\[
 \|D_w\|\le C(1+S_r),\quad
 -C(1+S_r^2)\le B_r\le C,\quad
 B_r\le C-c S_r^2,\qquad \|Z_\varnothing\|^2\le C N.               \tag{19}
\]
Indeed the four-term profiles have total squared amplitude $\sum_j a_j(r)^2=2\lambda_0^2 z_0^2$. Here $\lambda_0^2\asymp1/L$ since between $r_0$ and $N^{0.82}$ there are order $L$ dyadic scales with $p_j\ge1/2$. Their self products sum to $-\lambda_0^2 z_0^2+o(1)$ before scaling. The terminal latest-sample vector contributes $-\rho z_1^2$. Other profiles have squared height bounded in sum by $C(1+z_0^2/L+z_1^2)$ and nonpositive self products up to $o(1)$. For the bounded plane self product, the angular first-order part is orthogonal to the current vector. Taylor errors sum to $O(\sum 1/j)$, the radial derivative is supported on boundedly many scales and the ramp costs $O(\sum_j j/(Lr))$ where $r\gtrsim N^{0.90}$. Both paths in Sections 4 and 6 have bounded self products by the step and state bounds. Now use Section 3, (8), and the summable squared plane steps. The initial norms are bounded by the profile estimates, (7)'s source construction and the initial path and plane sizes.

The normal should have magnitude $O(1+S_r)$ and a negative intercept of comparable order, even at the final time. A fixed scalar drift would cost too much in comparisons at nearby times. We cancel its leading contribution by a latest-sample vector in another copy of the label coordinates. Fix $a_0$ large and a sufficiently large absolute offset $B_0$. Write
\[
 a_r=a_0(1+1/N)^r,\quad c_r^0=\sqrt N(a_r-a_0/2),\quad
 e_r=\frac{(-B_r-B_0-S_r)_+}{c_r^0},\quad
 c_r=c_r^0+\sum_{i=r_0}^{r-1} e_i.                                \tag{20}
\]
Only $r_0\le r<N$ needs $B_r,e_r$. Denote $d_r=c_{r+1}-c_r=a_r/\sqrt N+e_r$. Let $y_w$ be $Z_w$ together with the scalar $c_r$ and the latest-sample vector of amplitude $a_r$.

By (19), $B_0$ may be fixed so that
\[
 e_r\le \frac{C\sigma}{\sqrt N}
   \left(\frac{(1+x)^2}{L}+(x-0.18L)_+^2\right)
 \le \frac{C\sigma(1+x)^3}{\sqrt N\,L}.                            \tag{21}
\]
To see the first inequality, the constant in the bound for $-B_r$ and the constant part of $z_1^2\le2+2(x-0.18L)_+^2$ can both be absorbed into $B_0$. The second inequality uses $x\ge0.18L$ on the support of the last positive part.

For intercepts we need the partial sum only through $r$, since late adjustments can be larger. The integral estimate
$\sum_{i=1}^r(1+\log(N/i))^3\le C r(1+x)^3$
follows by substituting $i/r$ in the integral of this decreasing function. It gives $c_N=O(\sqrt N)$ and
\[
           0\le d_r\sum_{i=r_0}^{r-1} e_i
             \le C e^{-x}\big((1+x)^3+(1+x)^6\big)/L=o(1) .
\]
Hence the full self product is exactly
\[
 \langle g_w,y_w\rangle=-a_0a_r/2+
      \max(B_r,-B_0-S_r)+ d_r\sum_{i=r_0}^{r-1} e_i .
\]
By (19), choosing $a_0$ sufficiently large gives
\[
 -\langle g_w,y_w\rangle\asymp1+S_r,\qquad
 \|g_w\|\le C(1+S_r),\qquad \|y_\varnothing\|^2=O(N).              \tag{22}
\]
Moreover $\sqrt N d_r\ge c(1+S_r)$, by the last upper bound on $B_r$ in (19) when $S_r$ is large and by $a_r$ otherwise. Take $y^\star$ zero except for $-C_\star\sqrt N$ in the scalar coordinate, with $C_\star$ large enough. Then
\[
              \langle g_w,y^\star-y_w\rangle\le-2                 \tag{23}
\]
for every nonempty history.

It remains to control the comparison from (20). It equals
\[
 -a_r(a_s-a_r)+d_r(c_s-c_r)
 =\frac{a_r}{\sqrt N}\left(\sum_{i=r_0}^{s-1}e_i-
                      \sum_{i=r_0}^{r-1}e_i\right)+e_r(c_s-c_r).
\]
This is nonpositive for $s\le r$. For $s>r$, (21) bounds the expression by
$C\sigma (1+x)^6(s-r)/(NL)\le C\sigma(1+u^6)m(u)/L$
using $x=y+u$ and $(s-r)/N\le e^{-y}m(u)$. The constants in these bounds do not depend on $\sigma$ or on $\gamma\le1$.

Choose $\gamma$ in (9) so that $C_H\gamma<c_g/4$. The scaled bound (18) and the preceding comparison cost at most
$C\sigma(1+{\mathbf1}_{s>r}u^6)m(u)/L$ apart from negligible errors. In the backward direction the negative exponential in (9) pays this polynomial for all sufficiently large $u$, even with $\sigma=1$. On the bounded remaining backward interval and throughout the forward direction, take $\sigma>0$ small enough that (7) has slack to spare. For $N$ sufficiently large the errors are absorbed. If $u=0$, (7) and the rearrangement calculation are nonpositive without approximation. This proves (3).

### 9. Violations at the last time

Let $w,v$ have length $T$ and different final labels. Put $A_{\mathrm f}=\sqrt{\sigma\rho}\,z_1(\log(N/r_0))\asymp L$. The terminal latest-sample comparison is at least $A_{\mathrm f}^2$, since the new label supplies that amount and its predecessor can only contribute a nonnegative term. At the same depth, the deterministic paths, planes and scalar are unchanged. The offset latest-sample vector also contributes a nonnegative amount. By Section 3 the total absolute comparison of all the age profiles is $O(1+L+L^{3/2})$, since the terminal compensation has squared height $\sigma\rho z_1^{3/2}$ and the rotation profiles have total squared height $O(L)$. Use (8) for the remaining component. Consequently for all sufficiently large $N$,
\[
         \langle g_w,y_v-y_w\rangle\ge A_{\mathrm f}^2/2.          \tag{24}
\]
This compares **every** prescribed plane at terminal depth with every terminal state of a different last label. The last normal has norm $O(L)$ by (22).

### 10. Exact projections from zero

Let $e^{(i)}$ denote the $i$th unit vector in a new copy of $\mathbb R^n$. Take
\[
 a=K\sqrt N,\quad d=a/2,\quad \Delta=a/4,\quad b=20a,\quad b'=b+\Delta
\]
where $K$ is a sufficiently large fixed constant. These letters are local to the initialization argument. On lists of distinct labels of lengths one through $T+1$ we prescribe
\[
 X_i=(y_\varnothing,b,a e^{(i)}),\qquad
 X_{i,w}=\left(y_w,b',d e^{(i)}+\sum_{j\in w}e^{(j)}\right)
 \quad (w\ne\varnothing,\ i\notin w).                             \tag{25}
\]
The initial state is zero. For every nonempty actual list $p$ ending in $j$, put $G_p=X_{p^-}-X_p$. Define $C_j$ as the intersection over such $p$ of the half-spaces
\[
                 \langle G_p,z-X_p\rangle\le0.                  \tag{26}
\]
We check that each prescribed $X_p$ is feasible for the task it ends in. Then (26) at that very $p$ implies $X_p=P_{C_j}X_{p^-}$ by the Euclidean projection characterization.

**Planes from a singleton $j$.** The normal is $-X_j$. For every longer list $(i,w)$ ending in $j$, the supporting condition is
\[
 \langle X_j,X_{i,w}-X_j\rangle
 =\langle y_\varnothing,y_w-y_\varnothing\rangle+b\Delta+a(1-a)\ge0.
\]
Here $\|y_w\|=O(\sqrt N)$ follows from (23) by expanding the squared distance to $y^\star$ along successive steps. Thus the first term is bounded below by $-C N$, and $b\Delta=5a^2$. Increase $K$ as necessary.

**Planes from a pair $(i,j)$.** The normal is
$(g_{(j)},-\Delta,(a-d)e^{(i)}-e^{(j)})$.
At longer states of the form $X_{i',v}$, including all pairs, with $v$ ending in $j$, the first component contributes a nonpositive amount by (3). The scalar difference is zero. The marker at $i$ is at most $d$ and the one at $j$ equals one, giving a nonpositive contribution. At $X_j$ the comparison is
\[
 \|g_{(j)}\|^2+\Delta^2-d(a-d)-(a-1)\le0
\]
for large $N$ by (22) at the first step.

**Remaining planes.** For $p=(i,w)$ with $|w|\ge2$ ending in $j$ the normal is $(g_w,0,-e^{(j)})$. Against every nonsingleton ending in $j$ the result follows from (3) and the common marker one. Against $X_j$ use
\[
 \langle g_w,y_\varnothing-y_w\rangle
 \le\langle g_w,y_\varnothing-y_{(j)}\rangle
 \le \|g_w\|\|g_{(j)}\|=O(1+L)
\]
by (3) and (22). The marker contributes $-(a-1)$, which suffices.

Take $x^\star=(y^\star,b',0)$. The singleton comparison follows as before by increasing $K$, now with $-a^2$ in place of $a(1-a)$. At a pair the marker contribution is $-d(a-d)+1$, and at a longer list it is one. In either case the scalar difference is zero and (23) applies. Thus all sets contain this same point and $\|x^\star\|^2=O(N)$.

At $X_{i,v}$ with $|v|=T$, consider any $j$ other than the initial and final tasks. A constraint from a full list $(i',w)$ ending at $j$ has
\[
 \langle G_{i',w},X_{i,v}-X_{i',w}\rangle
 \ge A_{\mathrm f}^2/2,\qquad \|G_{i',w}\|\le C(1+A_{\mathrm f}).        \tag{27}
\]
Indeed (24) applies and the marker at $j$ is at most one. Such lists exist for every $j$ because $n\ge T+1$. The distance to even this one half-space proves (1).

### 11. Classification and the sampling laws

Write $t_p=\langle G_p,X_p\rangle$. At a singleton this is $-\|X_j\|^2$. At a pair it is
$\langle g_{(j)},y_{(j)}\rangle-\Delta b'+d(a-d)-1$, negative of order $N$. For all longer lists it is $\langle g_w,y_w\rangle-1$, negative with magnitude comparable to $1+S_r$ by (22). Therefore the signed feature $f_p=G_p/t_p$ represents (26) by $\langle f_p,z\rangle\ge1$. Its norm is uniformly bounded in all three cases. For a full list the hinge at the outputs in (27) is at least a constant times $A_{\mathrm f}$. In particular the signed prediction there is negative for sufficiently large $T$.

For an indexed sample list, including all the full lists already gives a constant fraction of the samples in each task. Indeed, counts at successive actual lengths $\ell$ ending at $j$ are $(n-1)!/(n-\ell)!$ for $1\le\ell\le k$. The ratio at $k-h$ to that at $k$ is at most $1/h!$. If distinct features are required, retain the defining vectors and add enough distinct multiples in $(1,2]$ of a full-list feature to occupy at least half the data set. They are redundant inequalities and their hinges are at least as large on the outputs in (27). One may realize both binary labels by reversing both an input and its label. Finally enlarge all states and sets by a fixed absolute factor, and divide all features by that factor, so every feature has norm at most one. Projections, the zero start, feasibility and signed predictions transform as claimed. This proves the squared-hinge assertion.

The first and last tasks contribute nonnegative losses. On a list of $k$ distinct tasks, the other $k-2$ terms obey (1) and its classification counterpart. A uniform fresh task also avoids the two exceptions with probability $1-2/n$. For independent uniform draws, the union bound on repeated indices is $k(k-1)/(2n)\le1/2$ when $n\ge k^2$. The same fixed sets work for every distinct sequence, proving the claims of Section 1.

### 12. Attribution and scope

The Gaussian comparison (7), the use of age profiles, the smooth negative-correlation path and the idea of canceling angular terms with a skew matrix come from [Zhong and Zhou, Appendix A](https://arxiv.org/pdf/2611.14811v2#page=28). Their smooth interpolation theorem allows scalar differences between histories and proves a lower bound on the gradient second moment for that class. Here (6), (15) and (16) implement comparisons by vectors compatible with zero scalar differences. The order of the forward and backward estimates in Sections 5–7 permits that substitution. Equations (20)–(23) control the offsets needed for a common point and bounded features. The zero-start initialization and the comparison across different last labels ensure the conclusion for previously seen tasks.

This is a statement about the exact sequential projection model in [Evron et al.](https://arxiv.org/abs/2306.03534). It does not treat finite positive regularization, one half-space per task, bounded dimension or a fixed maximum number of samples per task. The lower construction covers i.i.d. sampling and a random permutation. The upper bound for observed-task forgetting uses exchangeability and does not require independence.

## C. Sharp forgetting for projections onto polyhedral cones

This argument strengthens the squared-logarithm lower bound for convex projections in Part P. Here every supporting plane goes through **the same feasible point**, and the initial squared distance to that point is still of order the horizon. This rules out deleting the logarithms by requiring positive homogeneity. The example uses nonsymmetric cones. It does not treat linear subspaces or a single halfspace per task.

### 1. Statement

For every sufficiently large integer $k$ and every $n\ge k$ there are $n$ closed polyhedral cones $C_i$ in a finite-dimensional Euclidean space and a unit initial point $y_\varnothing$ such that on **every** ordered list of $k$ distinct tasks,
\[
    y_t=P_{C_{i_t}}y_{t-1},\qquad
    \operatorname{dist}(y_k,C_j)^2\ge c\frac{\log^2 k}{k}
                  \quad\text{for all } j\ne i_k.                    \tag{1}
\]
The constants are numerical. Thus the worst expected mean half-squared violation on the $k$ visited tasks, at initial norm at most $R$, has order $R^2\log^2(ek)/k$ for one random permutation or its prefix, and for exchangeable tasks, including i.i.d. sampling. For i.i.d. sampling use a uniform distribution over $n\ge k^2$ tasks for the lower bound. The same order holds for the population loss in this independent experiment and for the population average under a uniform permutation or prefix. For the upper estimates use the application of [Zhong and Zhou, Corollary 2.2](https://arxiv.org/pdf/2611.14811v2#page=3) and [Schliserman and Koren, Appendix A](https://arxiv.org/pdf/2610.25469v1#page=18) in Part P. The common point is zero. The step here is the exact projection, equivalently the unit gradient step on the half-squared distance. A fixed population of size exactly $k$ suffices in the permutation case. For i.i.d. sampling the population may depend on $k$.

The absence of an offset is essential to this statement. A general lifting of an affine instance into a larger space can preserve the path approximately by adding a huge constant coordinate. The ratio to the squared norm of the starting point can then become arbitrarily small. We use two moving scalar coordinates and a bounded vector indexed by the most recent label to enforce exact orthogonality.

### 2. The input needed from the polyhedral construction

Use Sections 2–7 of Part P with $T=k$ (no reserved first step), $r_0=\lfloor T^{4/5}\rfloor$, $N=T+r_0$, $L=\log N$, and $r=N-|w|$, $s=N-|v|$ for histories $w,v$ of distinct labels. Put $x=\log(N/r)$, $y=\log(N/s)$, $u=|x-y|$ and $m(u)=\min(1,u)$. In this note $Z_w$ is the vector in the **first paragraph** of Section 8 of the companion note. It contains the background and late components, without the offset or the initialization. Put $D_w=Z_{w^-}-Z_w$ for a nonempty history and $B_r=\langle D_w,Z_w\rangle$. Its dependence on $r$ only was shown there.

Fix the constants $\gamma$ and $\sigma$ of that construction sufficiently small and positive. There are $c_0,C_0>0$ independent of $N,n$ such that
\[
\begin{split}
 \|Z_\varnothing\|^2&\le C_0N,\qquad
 \|D_w\|\le C_0L,\qquad B_r\le C_0,\\
 \langle D_w,Z_v-Z_w\rangle&
 \le -c_0 (1+\mathbf1_{s>r}u^6)m(u)/L
                         \quad\text{for a common last label},       \tag{2}\\
 \langle D_w,Z_v-Z_w\rangle&\ge c_0 L^2
                \quad\text{at depth }T\text{ with distinct last labels}.
\end{split}
\]
For the middle line, (7) pays the bounded part of (9) by first shrinking $\gamma$. In the long backward range (9) then pays any fixed power of $u$ times $1/L$ once $u$ exceeds a fixed cutoff. On the remaining compact backward interval and in the forward direction shrink $\sigma$ in (18). This leaves the stated slack for a possibly smaller fixed $c_0$. The comparison at equal depth follows by rearrangement. The last line follows from the proof of (24) without its nonnegative offset contribution. The $\sqrt{\sigma\rho}\,z_1$ component remains present.

We need one additional estimate. For a number $\bar B$ of absolute value at most $C_1$, possibly depending on $N$,
\[
                     |B_r-\bar B|\le C_1 (1+x)^3/L.               \tag{3}
\]
Here are details, including the dependence on the externally supplied background. For $x\ge0.02L$, (19) gives $|B_r|\le C(1+L^2)$, which suffices. For $x<0.02L$ the angular ramp $\chi$ vanishes, the terminal clock is one and $p_r\le1/L$. The path in (9) contributes $O(1/L)$. The path in (13) contributes $O(\rho p_r)$ by its step and size bounds. Every constant-height age profile contributes a constant independent of $r$, with error $o(1/L)$ by the polynomially decaying estimates of Section 3. The four-term profiles have total squared height $2\lambda_0^2 z_0^2\le C(1+x)^2/L$, and their compensation has squared height $\lambda_0^2 z_0^{3/2}$. The extra terminal tag has constant self product on this early range. All these constant terms are bounded in sum.

For the remaining background use [Zhong and Zhou, proof of Lemma A.5, (A.19)–(A.26)](https://arxiv.org/pdf/2611.14811v2#page=36). At each dyadic scale $j$ the self product of the stationary record in (A.20) is independent of depth. The newest entry is always the same and the differences on older entries vanish beyond age $j$. The auxiliary indices provide every age up to $j$ even at the first step. Its self product is bounded by (A.21). For the Gaussian component write $d_j(r)=\sqrt j\exp(4r/j^2+2^{-10}[r/j-1]_{[0,1]})$. Its self product is
\[
 d_j(r)^2\left(\frac{d_j(r+1)}{d_j(r)}K_0-1\right),
 \qquad e^{-1/j^2}\le K_0\le1 .
\]
This is $O(1/j+\mathbf1_{j\le r<2j})$, since $N/j^2=o(1)$ uniformly. Sum over dyadic $j$ and apply the common squared scaling $2^{-8}/L$. The depth-dependent part is $O(1/L)$, the constant part is bounded. This proves (3).

### 3. Exact removal of the intercept

The next construction uses only (2)–(3). Define $t_r=r/N$, $H(t)=t+t^2/2$, $H_r=H(t_r)$ and $\delta_r=N(H_{r+1}-H_r)=1+t_r+1/(2N)$, so $1\le\delta_r\le2$. Choose constants $A$ large and then $K$ sufficiently large depending on $A$. Start with $a_{r_0}=A$, $v_{r_0}=K$ and recursively for $r_0\le r<N$ set
\[
\begin{split}
 \eta_r&=(a_r^2-B_r-\delta_rH_r)/v_r,\\
 v_{r+1}&=v_r+\eta_r/N,\\
 a_{r+1}^2&=a_r^2+\frac{2}{N}
                \left(\delta_r^2+\eta_r^2+\frac{\delta_r}{2N}\right).
\end{split}                                                       \tag{4}
\]
Take the positive square root. This recurrence runs backward through the training depths and uses only the already constructed numbers $B_r$. It prescribes a single collection of sets before any task order is selected.

For each nonempty history ending in $i$ append the coordinates
\[
        X_w=(Z_w,\sqrt N H_r,\sqrt N v_r,a_r e_i).                 \tag{5}
\]
Use a separate unit vector $e_0$ for the empty history, whose index is $N$. Put $G_w=X_{w^-}-X_w$. Since the predecessor's latest label is distinct,
\[
 \langle G_w,X_w\rangle=B_r+\delta_r H_r+\eta_r v_r-a_r^2=0.       \tag{6}
\]
For histories with common last label the appended contribution to the comparison is exactly
\[
 Q_{rs}=\delta_r(H_s-H_r)+\eta_r(v_s-v_r)-a_r(a_s-a_r).
\]
We show that for all such $r,s$,
\[
              Q_{rs}\le \tfrac12 c_0(1+\mathbf1_{s>r}u^6)m(u)/L.  \tag{7}
\]

#### Uniform bounds

Write $P_i=(1+\log(N/i))^3$ and $F_i=1+P_i/L$. For any fixed integer $j\ge0$ and $b\le N$,
\[
 \sum_{i=1}^b (1+\log(N/i))^j\le C_j b(1+\log(N/b))^j
\]
by integrating the decreasing function and substituting $i/b$. The same argument with an interval of length at most $b/2$, or just the supremum on that interval, gives for $a<b$ and $w=\log(b/a)$,
\[
 \frac1N\sum_{a\le i<b}P_i^j
 \le C_j\frac{b-a}{N}(1+\log(N/b))^{3j}.                          \tag{8}
\]
Indeed if $a<b/2$ use the full prefix sum. Otherwise $\log(b/a)\le\log2$.

Choose $A^2>C_0+4$. Then $\eta_i>0$, $v_i\ge K$ and $a_i\ge A$ by induction. Up to a first crossing of $a_i^2>A^2+12$ we have $\eta_i\le C_A F_i/K$. By (8), the sum of $\eta_i^2/N$ through the last step before the crossing is at most $C_A/K^2$. The $\delta$ terms in (4) add at most $8+2/N$. Taking $K$ large prevents the crossing. Consequently
\[
 A\le a_i\le\sqrt{A^2+12},\qquad K\le v_i\le K+C_A/K,\qquad
                  0<\eta_i\le C_A F_i/K                           \tag{9}
\]
with the last bound only required for $i<N$. In particular $\|X_\varnothing\|^2=O(N)$ and the appended step is bounded, since $F_i=O(L^2)$.

#### The comparison in both directions

Write $d=|s-r|/N$, $b=\max(r,s)$, $z=\log(N/b)=\min(x,y)$ and $P=(1+z)^3$. Work with distinct times. For any intervening index $i$ between $\min(r,s)$ and $\max(r,s)$ inclusive, (8) and (9) give
\[
 |a_i^2-a_r^2|\le 10d+C_A d(1+P^2/L^2)/K^2,\qquad
 |v_i-v_r|\le C_A d(1+P/L)/K .                                   \tag{10}
\]
Combining (3), (4), (9) and the Lipschitz bound on $\delta_i H_i$ gives
\[
 |\eta_i-\eta_r|
 \le \frac{C_A}{K}
     \left(d+\frac{P_i+P_r}{L}
          +\frac{d}{K^2}\left(1+\frac{P^2}{L^2}
                               +F_r(1+P/L)\right)\right).        \tag{11}
\]
For example the reciprocal difference term costs at most
$\eta_r |v_i-v_r|/K$. The estimate uses no continuity of $B_r$.

Use oriented sums from $r$ to $s$, meaning $\sum_{i=r}^{s-1}$ for $s>r$ and $-\sum_{i=s}^{r-1}$ for $s<r$. By (4) and $2a_r(a_s-a_r)=a_s^2-a_r^2-(a_s-a_r)^2$,
\[
 Q_{rs}=
 -\frac1{N^2}\sum_{r\to s}(i-r+1/2)\delta_i
 +\frac1N\sum_{r\to s}(\eta_r-\eta_i)\eta_i
 +\frac12(a_s-a_r)^2.                                           \tag{12}
\]
The first term is at most $-d^2/2$ in **either** direction by summing the half-integers. This is the role of the correction $\delta_r/(2N)$ in (4), including for adjacent depths.

To bound the middle term multiply (11) by $C_A F_i/K$, sum in absolute value and use (8). The factors $F_r$ occur at most once and $P_r\le C(P+\mathbf1_{s>r}u^3)$. Since $L\ge1$ and $K\ge1$, this gives
\[
 \left|\frac1N\sum_{r\to s}(\eta_r-\eta_i)\eta_i\right|
 \le\frac{C_A}{K^2}\left(d^2+
       \frac{d}{L}(1+P^3)(1+\mathbf1_{s>r}u^3)\right).             \tag{13}
\]
Indeed the terms with no factor $1/L$ are bounded by a constant times $d^2$. All others have total degree at most three in the $P_i,P,P_r$, after applying (8). The last term of (12) is, by (10) and $a_s+a_r\ge2A$, at most
\[
          \frac{25}{A^2}d^2+\frac{C_A}{K^4}
                  \left(d^2+\frac{d}{L}(1+P^4)\right).             \tag{14}
\]
Here we used $(a+b)^2\le2a^2+2b^2$. Finally $d=e^{-z}(1-e^{-u})\le e^{-z}m(u)$, and $e^{-z}(1+P^4)$ is bounded. Choose $A$ so that $25/A^2<1/8$, then increase $K$ enough to absorb the two remaining $d^2$ costs and leave at most the right side of (7). Equal times give zero exactly. This proves (7).

### 4. Realization and error

For each label $i$ take the intersection of the homogeneous halfspaces $\langle G_w,z\rangle\le0$ over histories ending in $i$. By (2), (6) and (7) every $X_v$ ending in $i$ is in this cone. The defining inequality at $v$ and equality in (6) give $X_v=P_{C_i}X_{v^-}$. This includes the very first actual projection.

At the last depth take any other final label $j$ and any length-$T$ comparison history ending in $j$, which exists since $n\ge T$. The two scalar coordinates have identical values at the two states. The latest-label comparison contributes $a_{r_0}^2$ plus a possible nonnegative contribution from the penultimate label. Thus the point violates the comparison plane by at least $c_0 L^2$, while the normal has norm $O(L)$. Distance to its halfspace is at least a constant times $L$. Since $\|X_\varnothing\|\asymp\sqrt N$, positive homogeneity allows normalization to a unit initial point without changing any cone. This proves (1).

The result gives a sharp order for cones in unbounded dimension. The number of inequalities may be very large. It gives no lower bound of that order for subspaces, fixed dimension, or a task chosen adaptively subject to additional restrictions.

## S. The stability exponent of general smooth interpolating SGD

The inverse power at the upper stability threshold is **two**. We give a dimension-free last-iterate upper bound with the known sharp large-time logarithms and a lower construction with constant terminal risk at time comparable to the inverse square of the distance to instability. The constants in both comparisons are absolute.

### 1. Statement

Suppose each $f_i$ is convex with $\beta$-Lipschitz gradient on a Euclidean space, $x^\star$ minimizes every $f_i$, and $f_i(x^\star)=0$. Let $F$ be the mean loss and $G$ the mean squared norm of the individual gradients. Take $k$ gradient steps, one sample per step, from a fixed point at distance at most $R$ from $x^\star$. The constant step size satisfies $0<b=\eta\beta<2$. Write
\[
  \tau=2/b-1,\quad \epsilon=\min(1,\tau),\quad D=k\epsilon^2,\quad
  L=1+\log(1+D),\qquad J=1+\frac{\log(1+D)}{\log(2+L/\epsilon)}.
\]
Thus $\epsilon$ is comparable to $\min(1,2-b)$ with absolute constants.

**Upper bounds.** For iid draws, including a population distribution, and for the first $k$ terms of a uniform permutation of a finite population,
\[
 \begin{split}
 \mathbb E F(x_k)&\le C R^2\min\{\beta,\ L^2 J/(\eta D)\},\\
 \mathbb E G(x_k)&\le C R^2\min\{\beta^2,\ L^2/(\eta^2 D)\}.
 \end{split}                                                       \tag{1}
\]
The same bounds hold for the averages over the observed positions of any exchangeable list of length $k$ with the common minimizer. Here $k\ge1$ and a fresh draw is independent of the output when computing population means. In a partial permutation the population mean includes already visited indices.

**Lower bounds.** There are absolute $b_0<2$ and $c>0$ such that for $b_0\le b<2$ and all $k\ge1$ one can have, simultaneously,
\[
       \mathbb E F(x_k)\ge c\beta R^2\min(1,D^{-1}),\qquad
       \mathbb E G(x_k)\ge c\beta^2 R^2\min(1,D^{-1}).                \tag{2}
\]
Each sampling convention in (1) admits finite examples, allowing dimension and population size to vary. We prove the lower bound for the population and observed means. In particular, at $k=\lfloor c_0/\tau^2\rfloor-1$ for the constant $c_0$ below, one instance works for **every** distinct list of this length. At longer horizons the inactive-task construction below is an expectation bound.

In particular no fixed logarithmic factor in $k$ permits a smaller inverse power than two in a uniform $1/k$ last-iterate bound, by taking $k$ of order $\tau^{-2}$. The upper bounds give that power with at most $\log^3(ek)/\log(2+\log(ek))$ for risk and $\log^2(ek)$ for the gradient moment. The claims match up to absolute constants when $D$ is bounded near the transition. They leave a gap in the joint dependence when $D$ tends to infinity with $b$ approaching two.

[Schliserman and Koren](https://arxiv.org/pdf/2610.25469v1#page=5) give the smooth upper estimate with third inverse power and cubed logarithm. [Zhong and Zhou](https://arxiv.org/pdf/2611.14811v2#page=3) sharpen the time factor and prove sharpness in time at the greedy step. The argument here uses their suffix comparisons. Averaging **the cost of the deleted segment** before bounding the last gradient avoids one of the inverse powers. At the other end of the proof, an age profile with alternating signs makes a near-reflection with a growing amplitude. A slowly varying group of rotating coordinates supplies the norm needed for that growth. A finite, positive decreasing age profile for each rotation cancels its angular comparison exactly at the discrete step.

### 2. Averaging the cost of a deletion

Scale the losses by $\eta$ so the step size is one and the gradient Lipschitz bound is $b$. Work in these units through Section 8. Translate $x^\star$ to zero. Write $T_i x=x-\nabla f_i(x)$. Smooth convexity gives
\[
 \begin{split}
 \|T_i x-T_i y\|^2+\tau\|\nabla f_i(x)-\nabla f_i(y)\|^2
       &\le\|x-y\|^2,\\
 \|T_i x\|^2+2\min(1,2-b) f_i(x)&\le\|x\|^2 .
 \end{split}                                                       \tag{3}
\]
For the first use cocoercivity. For the second use
$\langle\nabla f_i(x),x\rangle\ge f_i(x)+\|\nabla f_i(x)\|^2/(2b)$ and $\|\nabla f_i(x)\|^2\le2b f_i(x)$. These inequalities follow by applying the smooth upper quadratic to the function with a tangent subtracted, including the zero tangent at a minimizer.

For any exchangeable string of length $m$ let $x_t$ be the point after $t$ steps and set
\[
     g_t=\nabla f_{i_{t+1}}(x_t),\qquad
     v_t=\mathbb E f_{i_{t+1}}(x_t),\qquad
     s_t=(\mathbb E\|g_t\|^2)^{1/2}\qquad (0\le t<m).
\]
By (3),
\[
              \sum_{t<m}(v_t+s_t^2)\le C R^2/\epsilon .            \tag{4}
\]
For an interval of $h$ updates starting after step $a$ let $D_{a,h}=\mathbb E\|x_{a+h}-x_a\|^2$. Expanding around $x_a$, using convexity and dropping nonnegative loss terms gives
\[
 D_{a,h}\le
 \sum_{t=a}^{a+h-1}\left(s_t^2+2\mathbb E f_{i_{t+1}}(x_a)\right)
      =\sum_{t=a}^{a+h-1}s_t^2+2h v_a.
\]
The equality is exchangeability. Consequently
\[
                 \sum_{a=0}^{m-h}D_{a,h}\le C h R^2/\epsilon.       \tag{5}
\]
Bounding the displacement at one fixed start solely by the loss at that start can lose an additional factor near instability. In (5) the internal gradient costs occur at most $h$ times.

Delete updates $a+1,\ldots,a+h$ and process the remaining indices in their original order. At original time $j\ge a+h$ denote the shortened point by $x'_j$. It has taken $j-h$ updates. The gradient at $x'_j$ for the next original index has $L^2$ norm $s_{j-h}$ by exchangeability. Use (3) for the common suffix. For any $a+h\le q<m$,
\[
 \begin{split}
  \mathbb E\|x_q-x'_q\|^2&\le D_{a,h},\\
  \tau\sum_{j=q}^{m-1}(s_j-s_{j-h})^2&\le D_{a,h}.
 \end{split}                                                       \tag{6}
\]
The second inequality uses the reverse triangle inequality in $L^2$. Whenever $q-h\ge m/4$, choose the best deterministic $a$ between zero and $q-h$ by (5). This gives
\[
 D_{a,h}\le C h R^2/(\epsilon m),\qquad
 |s_q-s_{q-h}|^2\le b^2 D_{a,h}.                                  \tag{7}
\]
A separate choice for each lag and comparison is legitimate. No start is chosen after observing the random list.

### 3. The two effective cutoff scales

We prove the bounds for terminal pre-update observations in strings of length $m$, now using $D=m\epsilon^2$ in $L,J$. For bounded $D$ both bounds follow by nonexpansion and smoothness. Suppose $D\ge64$. Write $A=R^2/(m\epsilon^2)$.

First let $m/2\le j<m$. Double the window ending at $j$ through powers of two up to the largest power $p\le m\epsilon/8$. The mean of $s_t$ over this largest window is at most $C\sqrt A$ by (4). The means over the last $h$ and the last $2h$ differ by at most
\[
 \frac1{2h}\sum_{t=j-h+1}^j |s_t-s_{t-h}|
           \le C\sqrt A\min(1,\sqrt{h\epsilon}).                    \tag{8}
\]
For the first estimate inside the minimum use Cauchy–Schwarz and (6) with $q=j-h+1$, followed by (7). For the second use (7) at individual times. All earlier endpoints are at least $m/4$. The terms below $1/\epsilon$ sum geometrically. Above $1/\epsilon$ there are at most $C L$ terms, because the largest length is at most $m\epsilon$. Thus
\[
                       \max_{m/2\le j<m} s_j^2\le C A L^2.          \tag{9}
\]

Next put $M_l=l^{-1}\sum_{j=m-l}^{m-1}v_j$. Let $s=m-l$ and $r=s-h\ge m/2$. Delete $h$ updates as in (7) with $q=s$, and freeze the shortened point $x'_s$ as comparator for the last $l$ actual updates. At each of these updates the expected comparator loss is $v_r$, since its $r$ indices and this new label have the law of the initial $r+1$ indices. Expansion around the comparator gives
\[
 M_l\le v_r+\frac{D_{a,h}}{2l}+\frac1{2l}\sum_{j=s}^{m-1}s_j^2
          \le v_r+C A(L^2+\epsilon h/l).
\]
Average over $h=1,\ldots,v$ and combine with the last $l$ terms, as in [Zhong and Zhou, Corollary 3.10](https://arxiv.org/pdf/2611.14811v2#page=11). For $l+v\le\lfloor m\epsilon/4\rfloor$ and $v\ge1$,
\[
              M_l-M_{l+v}\le C A(L^2+\epsilon v/l).
\]
Use successive window sizes starting at one, multiplying by $\lceil 2+L^2/\epsilon\rceil$ until reaching $\lfloor m\epsilon/4\rfloor$, truncating the last multiplication there. The final mean is $O(A)$ by (4). The number of multiplications is at most $C J$, since
$\log(m\epsilon)=\log D+\log(1/\epsilon)$. This yields $v_{m-1}\le C A L^2 J$.

For an iid fresh draw or a uniform unused permutation index take $m=k+1$. For an index at a uniform observed position, omit that position, append it at the end and apply the same bounds with $m=k$ to the pre-update point. The rearranged list is exchangeable with the original law. The mean squared change from that point to the original output is at most $R^2/(\tau k)$ by nonexpansion and the pathwise step budget in (3). The mappings $\nabla f_i$ and $\sqrt{2 f_i}$ have Lipschitz constants $b$ and $\sqrt b$, respectively, the second by the smooth upper quadratic and the self bound. Minkowski's inequality therefore transfers both conclusions. In a permutation combine the observed and unused groups with their population weights. Nonexpansion also gives $F\le bR^2/2$, $G\le b^2R^2$. Dividing by the corresponding powers of the step size proves (1).

### 4. A lower-bound interpolation problem

Take $0<\tau\ll1$, so $b=2/(1+\tau)$, and put
\[
        \gamma=(1-\tau)/2,\qquad \alpha=(1+\tau)/2=1/b.
\]
Choose a small fixed constant $c_0>0$ later. We construct a system for all distinct words of length at most $m$ over a finite alphabet, where $m\tau^2\le c_0$. The alphabet may be larger or smaller than $m$. At a word $w$ write $t=\tau(|w|-m)\le0$, $u_t=e^t$. Its predecessor $w^-$ has time $t-\tau$. We prescribe states $y_w$, gradients $g_w=y_{w^-}-y_w$, and points
\[
                    p_w=y_w+\gamma g_w .
\]
When dealing with a pair of words we write their times as $t,s$, reserving subscripts $w,v$ for words. We seek nonnegative heights $h(t)$ such that, for nonempty words with the same last letter,
\[
 \begin{split}
   \langle g_w,p_v-p_w\rangle&\le h(s)-h(t),\\
   h(t)&\le\langle g_w,p_w\rangle .
 \end{split}                                                       \tag{10}
\]
Indeed, for each letter $i$ take $H_i$ to be the maximum of zero and the affine functions $h(t)+\langle g_w,z-p_w\rangle$ for words ending at $i$. Then $H_i(0)=0$, $H_i(p_w)=h(t)$ and $g_w\in\partial H_i(p_w)$. The function
\[
                f_i(x)=\min_z\{H_i(z)+b\|x-z\|^2/2\}
\]
is nonnegative, convex and $b$-smooth with $f_i(0)=0$. Indeed the unique minimizer $z(x)$ satisfies $b(x-z(x))\in\partial H_i(z(x))$. Monotonicity gives that $x-z(x)$ is 1-Lipschitz. Testing the minimum at either minimizer proves differentiability with gradient $b(x-z(x))$. Since $y_{w^-}=p_w+\alpha g_w$, we obtain
\[
             \nabla f_i(y_{w^-})=g_w,\qquad
             f_i(y_{w^-})=h(t)+\frac{\alpha}2\|g_w\|^2.            \tag{11}
\]
This is the smooth convex interpolation argument specialized to the step near two. We will have $\|y_\varnothing\|\le C$ and $\|g_w\|^2\ge c e^t$.

#### Aligned inner products

Represent a state by an age sequence for each of several orthogonal components. Its coordinates are labels. The newest letter has age zero, the next one age one, and so on. Append an infinite ordered list of dummy labels at ages $|w|,|w|+1,\ldots$ and use zero on unused real labels. Let $S$ be right shift with a zero at the beginning. If $B(t)$ is the age sequence, the step and interpolation point in the current order are exactly
\[
          g(t)=S B(t-\tau)-B(t),\qquad
          p(t)=\alpha B(t)+\gamma S B(t-\tau).                     \tag{12}
\]
For an ordinary component depending only on time the same notation uses $S=I$. We compare two words with the same last label. In every age component we will show that aligning all the old ages maximizes the cross inner product. Therefore it suffices to prove
\[
  0\le h(t)\le F_0(t,t),\qquad
  F_0(t,s)-F_0(t,t)\le h(s)-h(t),\qquad
  F_0(t,s)=\sum_{\rm components}\langle g(t),p(s)\rangle.          \tag{13}
\]
The self product is always aligned. We use direct sums and one integral of orthogonal components over frequencies in $[1,2]$, with Lebesgue measure. The finitely many actual state vectors span a finite-dimensional real space, containing all their steps and interpolation points. Replace them there by Euclidean coordinates via an isometry. No dimension or sparsity bound is required.

#### A four-vector calculation for finite ages

Fix a finite vector $f$ with entries $F\,2^{-j}$ at ages $0,\ldots,13$, entry $(3/10)F2^{-13}$ at age 14 and zero afterwards, where $F$ is a sufficiently large **absolute** constant. Define unit vectors
\[
   A_1=(e_1-8e_4)/\sqrt{65},\qquad
   A_2=(e_8-8e_{11})/\sqrt{65},\qquad
   U=(A_1+S A_2)/\sqrt2,\quad V=(S A_1-A_2)/\sqrt2 .
\]
Here $e_j$ is the coordinate vector at age $j$. The two vectors $U,V$ are orthonormal, and $U,V,SU,SV$ are each orthogonal to $f$ and $Sf$. Indeed each relevant pair of coordinates of $f$ or $Sf$ is in ratio eight. Their locations also show
\[
 \langle SU,U\rangle=\langle SV,V\rangle=0,\qquad
 \langle SU,V\rangle=1/2,\qquad \langle SV,U\rangle=-1/2.
\]
Thus, with $n(a)=U\cos a+V\sin a$,
\[
              \langle S n(a),n(b')\rangle=\tfrac12\sin(b'-a).
                                                                    \tag{14}
\]
We use age profiles of the form
\[
  B(t)=\sqrt\tau\,r_t\{f+q_t n(\omega t)\},
     \qquad |q_t|\le4,\quad 1\le\omega\le2,
\]
where $r_t=1$ or $1/2\le r_t\le2$ with $r_{t-\tau}/r_t\to1$ uniformly. The old entries of $g(t)$ and $p(t)$ in (12) are nonnegative and nonincreasing, for $F$ large and then $\tau$ small. For $g$ the equal-radius background on ages $j=1,\ldots,13$ is $F2^{-j}$, followed by $0.7F2^{-13}$ and $0.3F2^{-13}$. For $p$ it is a positive combination of decreasing shifted sequences, strictly decreasing through the final drop to zero. The finitely many strict gaps dominate the bounded perturbation by the choice of $F$, and the tail after position 15 is identically zero. Rearrangement now maximizes the cross term by aligning ages outside the common newest coordinate. The construction (14) uses entries only through age 13, so the taper at age 14 does not affect any orthogonality identity.

### 5. An exactly even cross correlation at the discrete step

Choose parameters $A\ge1$ large and $a_0>0$ small, and put
\[
          r_t=1-A\tau t-a_0 u_t,\qquad
          d_t=r_{t-\tau}-r_t=A\tau^2+a_0(1-e^{-\tau})u_t .          \tag{15}
\]
We take $c_0$ sufficiently small that $A c_0\le1/4$, and $a_0\le1/4$, so these radii satisfy the preceding bounds on the entire time interval. The positive parameters are fixed before sending $\tau$ to zero.

For each $1\le\omega\le2$ take a time-only plane $r_t(\cos(\omega t),\sin(\omega t))$ and a distinct age profile
\[
                 r_t\{\sqrt\tau\, f+\sqrt{2\tan(\omega\tau)}\,
                                                     n(\omega t)\}.
\]
Integrate over the frequencies. Denote the resulting unit-radius path by $V_t^\circ$, removing the factor $r_t$ from both parts. Let $S$ act as identity on time-only planes. With $v=s-t$ define
\[
 K_0(v)=\langle V_t^\circ,V_s^\circ\rangle,\qquad
 K_1(v)=\langle S V_{t-\tau}^\circ,V_s^\circ\rangle .
\]
The two kernels are even, **exactly**. In fact
\[
 \begin{split}
 K_0(v)&=\tau\|f\|^2+\int_1^2(1+2\tan(\omega\tau))\cos(\omega v)\,d\omega,\\
 K_1(v)&=\tau\langle Sf,f\rangle+
              \int_1^2\sec(\omega\tau)\cos(\omega v)\,d\omega .
 \end{split}                                                       \tag{16}
\]
To see the second equality, (14) adds $\tan(\omega\tau)\sin(\omega(v+\tau))$ to $\cos(\omega(v+\tau))$. This cancellation at the actual time lag is why the angle is implemented with a tangent.

Define $K(v)=\int_1^2\cos(\omega v)\,d\omega$. Both kernels differ from $K$ in values and first two derivatives by at most $C\tau$, with constants depending only on the fixed $f$. Also $K(0)=1$ and
\[
                     1-K(v)\ge c_K\min(1,v^2).                    \tag{17}
\]
Indeed the second derivative at zero is strictly negative, no nonzero argument gives equality for the whole interval of frequencies, and $|K(v)|\le2/|v|$ at infinity.

The aligned cross term of this group is, by (12) and (16),
\[
 \begin{split}
 F_R(t,s)&=(\gamma r_{t-\tau}r_{s-\tau}-\alpha r_t r_s) K_0(v)
       +(\alpha r_{t-\tau}r_s-\gamma r_t r_{s-\tau}) K_1(v)\\
 &=d_t r_s K(v)+E(t,s),\\
 E(t,s)&=d_t r_s(K_0-K)(v)+\gamma d_t d_s K_0(v)\\
 &\quad +(\tau r_t r_s+\alpha d_t r_s-\gamma r_t d_s)(K_1-K_0)(v).
 \end{split}                                                       \tag{18}
\]
We record the quantitative bounds used below. Constants $C$ here and below can depend on the fixed age vectors. The notation $C_A$ also allows dependence on $A$. For $\tau$ small depending on $A$,
\[
 \begin{split}
  |E(t,s)|+|\partial_s E(t,s)|+|\partial_s^2 E(t,s)|&\le C\tau^2,\\
  |\partial_s E(t,t)|&\le C_A(\tau^3+\tau^2 u_t).
 \end{split}                                                       \tag{19}
\]
In the second line $\partial_s$ always means differentiation before setting $s=t$. For the first line use $d_t\le2\tau$, $|r'_t|+|r''_t|\le2$, and $|d'_t|+|d''_t|\le2\tau$. For the second, the derivatives of all three kernels vanish at zero. Every remaining differentiated term contains $r'_t=-A\tau-a_0 u_t$ or $d'_t=a_0(1-e^{-\tau})u_t$, giving the claimed extra factor. These estimates are uniform even when the horizon in scaled time tends to infinity.

### 6. The large gradient and two sine terms

Choose $e_0=a_0^{3/2}$. In separate label coordinates use the unit vector $w_j=\sqrt{1-q^2}(-q)^j$ for $j\ge0$, with $q=1-4\tau$ and state sequence $\sqrt{e_0}\,u_t^{1/2}w$. This is an alternating geometric profile. In (12) the old gradient entries are proportional to $(e^{-\tau/2}+q)(-q)^{j-1}$ and the old $p$ entries to $(\gamma e^{-\tau/2}-\alpha q)(-q)^{j-1}$. Both prefactors are positive for small $\tau$ since $(\gamma e^{-\tau/2}-\alpha q)/\tau\to3/4$. Thus the old parts are positive multiples of one another at alignment, and Cauchy–Schwarz proves the desired cross bound for any reassignment. The newest coordinates still align because the last letters agree.

Using $\langle Sw,w\rangle=-q$ gives the exact cross term and squared step size
\[
 \begin{split}
 F_A(t,s)&=-C_\tau\tau e_0 \sqrt{u_tu_s},\\
 C_\tau&=(\alpha-\gamma e^{-\tau})/\tau+q e^{-\tau/2}\ \longrightarrow\ 5/2,\\
 \|g_A(t)\|^2&=e_0 u_t\big(1+e^{-\tau}+2q e^{-\tau/2}\big).
 \end{split}                                                       \tag{20}
\]
The last line is the source of the large gradient. The cross term is smaller by order $\tau$.

We add two age profiles in fresh coordinates. For $\lambda=1/2,1$, let
\[
 b_{1/2}=C_\tau e_0/2+\sqrt\tau,\qquad b_1=a_0^2,\qquad
 B_\lambda(t)=\sqrt\tau\{ f+\sqrt{b_\lambda}\,u_t^\lambda n(2t)\}.
\]
These meet the bounds after (14). In the sum of their aligned comparisons there is a constant $Q_\tau$ with $|Q_\tau|\le C\tau^2$, and the rest is
\[
 \frac{\tau}2\sin(2v)
       \big(b_{1/2}\sqrt{u_tu_s}+b_1u_tu_s\big)
                  +E_S(t,s),                                     \tag{21}
\]
where $|E_S|+|\partial_s E_S|+|\partial_s^2 E_S|\le C\tau^2\sqrt{u_tu_s}$. Indeed the background step is $\sqrt\tau(Sf-f)$ with self product against $\sqrt\tau(\alpha f+\gamma S f)$ equal to $-\tau^2\|Sf-f\|^2/2$. It has no cross terms with the modulation, by (14) and its orthogonality conditions. For the remaining term factor out $\tau b_\lambda u_t^\lambda u_s^\lambda$. Setting $\tau=0$ in the residual coefficient gives
\[
 \left\langle S n(2t)-n(2t),\tfrac12(n(2s)+S n(2s))\right\rangle
                      =\tfrac12\sin(2v).
\]
Replacing $e^{-\lambda\tau}S n(2(t-\tau))$ by $S n(2t)$, and likewise at $s$, costs $O(\tau)$ even with two derivatives in $s$, since all frequencies are fixed. The same applies to replacing $\gamma,\alpha$ by $1/2$. This proves (21).

### 7. Exact supporting inequalities

Let $F_0$ be the sum of (18), (20), (21) and the constant $Q_\tau$. In (13) use
\[
 h(t)=\frac{A}{8}\tau^2+\int_{-m\tau}^{t}\partial_s F_0(v,v)\,dv .
                                                                    \tag{22}
\]
In this integral the symbol $v$ denotes the common time. The derivative is in the second argument only. The point of (21) is to make this primitive small and nonnegative over a long time interval.

#### Height budget

By the explicit formulas,
\[
 h'(t)=d_t r'_t-\tfrac12 C_\tau\tau e_0 u_t
        +\tau(b_{1/2}u_t+b_1 u_t^2)
        +O_A(\tau^3+\tau^2u_t)
       =\tau^{3/2}u_t+O_A(\tau^3+\tau^2u_t).                        \tag{23}
\]
Indeed $d_t r'_t=-a_0^2\tau u_t^2+O_A(\tau^3+\tau^2 u_t)$. The explicit diagonal derivative also gives $|h''(t)|\le C_A\tau^2+C\tau^{3/2}u_t$. To check this last assertion, differentiate (23) using the individual terms in (18) and (21). Along the diagonal every kernel in (18) is evaluated at zero and the first kernel derivatives stay zero. The derivatives of $r'_t,d'_t$ in the remainder are bounded by $a_0 u_t,a_0\tau u_t$, respectively. The sine-modulation residual is a linear combination of $u_t$ and $u_t^2$ with coefficients $O(\tau^2)$. In particular, once $\tau$ is sufficiently small,
\[
       -C_A\tau^3\le h'(t)\le C_A\tau^3+2\tau^{3/2}u_t.
\]
It follows that
\[
  (A/8-C_A c_0)\tau^2\le h(t)
       \le (A/8+C_A c_0)\tau^2+2\tau^{3/2}u_t .
\]
On the other hand the diagonal formulas give
\[
 F_0(t,t)\ge d_t r_t-C\tau^2-3\tau e_0 u_t,\qquad
              d_t\ge A\tau^2+(a_0/2)\tau u_t.                     \tag{24}
\]
Taking $a_0$ small, $A$ large, $c_0$ small depending on $A$, then $\tau$ small, gives $0\le h(t)\le F_0(t,t)$ uniformly. In making these choices the constants $C$ in (19), (21) and (24) are independent of $A$.

#### Close times

Fix $t$ and consider
\[
 R(t,s)=F_0(t,s)-F_0(t,t)-h(s)+h(t)-d_t r_t(K(s-t)-1).
\]
This and its first $s$ derivative vanish at $s=t$, by (22) and evenness. For $|s-t|\le1$ we have
\[
 |\partial_s^2 R(t,s)|
 \le C\big((A\tau+a_0)d_t+\tau^2+
              \tau(e_0+a_0^2+\sqrt\tau)u_t\big)
                       + C_A\tau^2 u_t+C_A\tau^3.                  \tag{25}
\]
For the main term use $d_t(r_s-r_t)K(s-t)$ with $|r'_s|+|r''_s|\le A\tau+2a_0$. Use (19) for the error in (18), and $u_s\le e u_t$ for (20)–(21). For $h''$ the differentiation in (23) gives the more explicit bound $C_A(\tau^3+\tau^2u_s)+C\tau^{3/2}u_s$, as is also seen there by differentiating $d_t r'_t+a_0^2\tau u_t^2$. This proves (25). Relative to $d_t$, the right side can be made less than $c_K/2$. Indeed the ratios to control are bounded by constants times $a_0$, $1/A$, $(e_0+a_0^2)/a_0$, and terms tending to zero for fixed parameters. Taylor's formula and (17) give $F_0(t,s)-F_0(t,t)\le h(s)-h(t)$ since $r_t\ge3/4$.

#### Separated times

For $|s-t|>1$, (17) and $|r_s-r_t|\le A c_0+a_0$ imply
\[
           d_t(r_s K(s-t)-r_t)\le-\tfrac12 c_K d_t
\]
when $a_0$ and $A c_0$ are small enough. The errors from (18) and (21) are $O(\tau^2)$ in the comparison. Importantly the entire sum of (20) and the leading part of (21) at $(t,s)$ is nonpositive. Indeed $u_tu_s\le\sqrt{u_tu_s}$, $|\sin(2v)|\le1$ and $(b_{1/2}+b_1)/2\le C_\tau e_0$ for $a_0$ small and then $\tau$ small. Subtracting their diagonal costs at most $3\tau e_0 u_t$. The possible positive cost of $h(t)-h(s)$ is at most $C_A c_0\tau^2+2\tau^{3/2}u_t$ by (23). These costs sum to less than $c_K d_t/2$ by (24) and the same order of choices. This proves the separated comparisons.

All comparisons hold at equal times as well. The aligned inequality there is equality, and rearrangement or Cauchy–Schwarz covers different words. For clarity, first fix the background $f$, hence $c_K$ and absolute bounds in the preceding estimates. Choose $a_0$ small enough for every small-ratio requirement involving $e_0/a_0=\sqrt{a_0}$, then $A$ large enough to absorb the absolute multiples of $\tau^2$. Next choose $c_0>0$ to meet all restrictions on $A c_0$ and $C_A c_0/A$. Finally take $\tau$ small depending on these fixed choices. This proves (13), hence (10).

### 8. Terminal evaluation and arbitrary horizons

The initial state has norm bounded by an absolute constant. This follows from (16) at zero, the unit norm of $w$ and the fixed backgrounds in (21). The plane part also keeps its norm bounded away from zero. Put $m=\lfloor c_0/\tau^2\rfloor$. For every list of $l$ distinct active letters with
\[
                         m-5/\tau\le l\le m-1                     \tag{26}
\]
evaluating at its output gives both mean loss and gradient moment bounded below by positive constants. To prove this, for an active letter $i$ delete its occurrence if present and otherwise keep the list as is. Call the output $z_i$. The word obtained by appending $i$ is valid, of length $l$ or $l+1$. Equations (11) and (20) give $f_i(z_i)\ge c$ and $\|\nabla f_i(z_i)\|^2\ge c$, uniformly since its time is at least $-5$. For the actual output $z$, the squared differences $\|z_i-z\|^2$ sum to at most $C/\tau$ by (3). Thus their mean over the $l$ observed letters, or over all active letters, is $O(1/(\tau l))=o(1)$. The Lipschitz argument of Section 3 proves the assertion.

For $k\ge m-1$ one can use inactive letters with the zero loss to place the active length in (26). Here are details including a finite construction for iid draws. Choose the active mass $p$ to give a mean active count $kp$ within $1/4$ of $m-2/\tau$. In a population of size $n$ round $np$ to an integer, taking $n\ge 16k^2$ sufficiently large. For instance start with $p=(m-2/\tau)/k$ and round to the nearest multiple of $1/n$. The iid or hypergeometric number of active samples has variance at most $kp\le m$. Decrease $c_0$ if needed. By Chebyshev the event $|l-kp|\le1/\tau$ has probability at least $3/4$ and implies (26) for sufficiently small $\tau$. In the iid case repetitions of any label have probability at most $k(k-1)/(2n)$. Hence with probability at least one half (26) holds with distinct active letters. At those outputs the uniform mean over all $n$ indices is the active mean times $p\gtrsim m/k$, and the observed mean is the corresponding active observed mean times $l/k\gtrsim m/k$. On the complement all losses and squared norms are nonnegative. For a full pass through a population of size $k$ one may instead choose exactly $m-1$ active letters. When $k=m-1$ the construction with no inactive letters gives the all-distinct assertion.

For $k<m-1$ and $k$ sufficiently large choose $\tau'=\sqrt{c_0/(k+1)}\ge\tau$, so the construction with this parameter and depth $k+1$ has smoothness $2/(1+\tau')\le b$ and gives constant risk with all letters active. Use a large finite alphabet for the iid case. For the remaining bounded $k$ use the same one-dimensional quadratic of curvature $1/(2(k+1))$ at every letter. Its loss and squared gradient at the output from unit distance have positive absolute lower bounds over that fixed finite set of $k$.

Finally if the initial norm is $R_0$, scale every state by $a=R/R_0$ and the losses to $a^2 f_i(\cdot/a)/\eta$. The physical smoothness bound is $\beta=b/\eta$, the step is $\eta$, and loss and gradient second moment are scaled by $a^2/\eta$ and $a^2/\eta^2$. Since $b$ stays between one and two, (2) follows.

### 9. Interpretation

The lower proof needs the nonlinearity of the max-affine envelope. The broad use of history interpolation and age interactions follows [Zhong and Zhou, Appendix A](https://arxiv.org/pdf/2611.14811v2#page=28), but the regime is different. Formula (16) cancels a discrete phase exactly with finitely many old ages. The newest coordinate of (20) has small amplitude, while the old alternating sequence has a large gradient norm. The height (22) must stay small enough to permit a common minimizer while canceling every first derivative.

The upper proof uses exchangeability at deterministic indices. It does not supply guarantees for an adversarial order, diminishing steps, noise at the optimum, or nonconvex losses. The comparison to quadratic stability requires a different proof. Part J gives the complementary lower bound for long horizons near the upper threshold.

## J. A joint minimax law for smooth interpolating SGD near instability

Use the step-one normalization and interpolation criterion S(10)–(13) from Part S. We prove a lower bound growing with the effective horizon. We use a continuum of Gaussian features with an explicit rational kernel, and a separate family of finite-age rotations. At each word, we subtract a recency vector from its indicator. A single vector with twice the decay length controls the resulting errors at a bounded cost even on very long horizons.

### 1. Statement

Use the notation of S §1. There is an absolute constant $\tau_0>0$ such that for $0<\tau=2/(\eta\beta)-1\le\tau_0$ and $D=k\tau^2$, the sharp orders with absolute comparison constants are
\[
 \sup\mathbb E G(x_k)\asymp\beta^2 R_{\rm in}^2
                      \min\{1,L^2/D\},\quad
 \sup\mathbb E F(x_k)\asymp\beta R_{\rm in}^2
                      \min\{1,L^2J/D\},                           \tag{1}
\]
where $L=1+\log(1+D)$, $J=1+\log(1+D)/\log(2+L/\tau)$ and $R_{\rm in}$ is the allowed starting radius. Both bounds hold under the sampling conventions of S. For sufficiently large $D$, the same lower examples will work for every distinct-letter word of length $k$, for every population size $n\ge k$. A population of size at least $k^2$ suffices for the iid conclusion.

S gives both upper bounds and the lower orders for bounded $D$.

We now assume $D$ sufficiently large, rescale to step one, and take words of length at most $m=k+1$. For each word $w$, use
\[
    B=C_0 m\tau^2,\quad \ell=\log B,\quad r_*=B^{4/5},\quad
    r=r_*+(m-|w|)\tau .
\]
The second word $v$ uses $s$ in place of $r$. Thus the predecessor of $w$ has time $r+\tau$. We use $s<r$ for forward comparisons. All large and small fixed constants will be chosen before taking $D$ large. Scores in this proof are inner products **divided by** $\tau$,
\[
   \mathcal F(w,v)=\langle g_w,p_v\rangle/\tau,\qquad
   g_w=y_{w^-}-y_w,\quad p_w=y_w+\gamma g_w,\qquad
   \gamma=(1-\tau)/2,\quad \alpha=1-\gamma .
\]
After assigning a physical height $h(r)$ we need
\[
  0\le h(r)\le \tau\mathcal F(w,w),\qquad
  \mathcal F(w,v)-\mathcal F(w,w)\le (h(s)-h(r))/\tau               \tag{2}
\]
for words ending in the same letter. The allowable dimension is arbitrary. For the finitely many histories all Hilbert vectors can be replaced by their coordinates in the finite span of the states.

### 2. Scales and a feature that sees the number of differing letters

Define
\[
 R(r)=\begin{cases}
 r & r\le B,\\
 B(1+z-z^2/2),\quad z=r/B-1 & B\le r\le2B,\\
 3B/2 & r\ge2B .
 \end{cases}
\]
Write $R=R(r)$, $S'=R(s)$, $z=S'/R$, $v_0=\log z$, $I=(R(r+\tau)-R)/\tau$ and $I'=(R(s+\tau)-S')/\tau$. Set
\[
 \psi(r)=\begin{cases}\sqrt{r/B}&r\le B,\\
                \exp(-(r/B-1)/4)&r\ge B,\end{cases}
 \qquad w_r=M\tau\min(1,r/B)+\psi(r)/100 .
\]
Here $M$ is a large constant. Give the mesh times a multiplier $a_r$ with
\[
      a_{r_*}=1,\qquad a_{r+\tau}=a_r(1+\tau w_r/R).
\]
The elementary integral comparison for this product gives $1\le a_r\le2$. Indeed, the $\psi$ contribution to its log is at most $0.07$ eventually, integrating $1/(100\sqrt{rB})$ below $B$ and an exponential beyond. The remaining contribution is at most $M\tau+2M/C_0+o(1)$. Below $B$ a summand of this upper bound is exactly $M\tau^2/B$, and above $B$ it is at most that much, with only $m$ steps altogether. Choose $C_0$ large compared with $M$ and $\tau_0$ small after the other choices. We can and do require $M\tau\le1/100$. There is no restriction involving $\tau\log B$. Whenever $|s-r|\le R$, the ratio of $w_s$ to $w_r$ is bounded above by an absolute constant if $s\ge r$. For $|s-r|\le R/2$ both ratios are bounded. It follows that
\[
     |a_s/a_r-1|\le C w_r |s-r|/R\quad (|s-r|\le R/2).             \tag{3}
\]

#### Two scales of memory

For each word let $e=e_w$ be the indicator of its used real letters, zero on all dummies. Write $e'=e_v$ for the second word, and put
\[
 d=\tau\|e-e'\|^2\ge |s-r|,\qquad b_*=\min(1,d/R).
\]
The ages are those of S §4, with infinitely many dummy labels after the real ones. Set $K=B^{2/5}$. Define $X$ and $Y$ to have entries $(1-1/K)^j$ and $(1-1/(2K))^j$ at each age $j$, zero on unused real labels. Use $A=e-X$, so the newest coordinate is zero. In this geometric modification of [Zhong and Zhou, Appendix A](https://arxiv.org/pdf/2611.14811v2#page=35), deletion of the newest label gives
\[
  A_{w^-}=A-\Delta,\qquad \Delta_i=X_i/(K-1)
           \text{ on old ages, zero otherwise},\qquad
  \|\Delta\|^2=n_0=1/(2K-1).
\]
In the following estimates the two words have the same last letter. Put
\[
   V_2=\|Y-Y'\|^2,\qquad V_1=\|X-X'\|^2,\qquad D_A=\tau\|A-A'\|^2 .
\]
The reason to use twice the width in $Y$ is that
\[
 \begin{aligned}
 V_1&\le9V_2,&
 0\le \langle e-e',X-X'\rangle&\le V_2,&
 |D_A-d|&\le11\tau V_2,\\
 \big|\langle\Delta,A-A'\rangle\big|
       +\big|\langle\Delta',A'-A\rangle\big|&\le C V_2/K,&
 \|\Delta-\Delta'\|^2&\le C V_2/K^2 .
 \end{aligned}
\]
Indeed entrywise $X=Y^\lambda$ for some $2\le\lambda\le3$ when $B$ is large. The map has Lipschitz constant three on the unit interval. On any real label present in just one word its $X$ entry is at most its squared $Y$ entry. The inner product of $\Delta$ with $e-e'$ is thus in $[0,V_2/(K-1)]$. Also $\langle\Delta,X-X'\rangle=V_1/(2(K-1))$ by the common newest label and the common norm of $X,X'$. These estimates give all the stated bounds.

Use a vector $c_Y\sqrt\tau\,Y$ in an orthogonal summand, with $c_Y$ a large fixed constant to be chosen. Write $G_w=Y_{w^-}-Y_w$. On the newest label it equals $-1$, and on old ages it equals $Y_i/(2K-1)$. Thus $\|G_w\|^2=1+1/(4K-1)$ for every word. Its score difference after scaling is exactly
\[
 c_Y^2\langle G_w,Y'-Y+\gamma(G_v-G_w)\rangle
   =-c_Y^2\left(\frac{V_2}{2(2K-1)}
                     +\frac{\gamma}{2}\|G_v-G_w\|^2\right).
\]
Its self score is $-c_Y^2\tau\|G_w\|^2/2$ since predecessor and current states have the same norm. Its initial squared norm is $O(c_Y^2\tau K)$. This fixed component will pay all discrepancies of size $O(V_2/K)$ without a term proportional to the number of scales.

#### The rational kernel and its actual increments

At each scale $j>0$ use a unit Gaussian feature $\Phi_j(A)$ with inner product $\exp(-\kappa\tau\|A-A'\|^2/j)$, where $\kappa$ is a large fixed constant. For example use complex Gaussian phases with the real inner product, with frequency of covariance $(2\kappa\tau/j)\operatorname{Id}$ on the finite span of the inputs. Integrate the state
\[
                a_r(R/j)e^{-R/j}\Phi_j(A)
\]
in the direct integral with measure $dj$. The inner product of the two states is
\[
    a_r a_s C(R,S',D_A),\qquad
              C(R,S',l)=\frac{R S'}{R+S'+\kappa l}.                \tag{4}
\]
Indeed substitute $1/j$ in the integral. At every time its squared norm is at most $3B$.

In the four terms of $\langle g_w,p_v\rangle$, when we pass to the predecessor in just one input the distance parameter in (4) becomes $D_A+\tau n_0+O(\tau V_2/K)$. When we use both predecessors it becomes $D_A+O(\tau V_2/K)$. This follows by expanding the squared norms and using the estimates above. Dropping both kinds of error costs at most $C_\kappa V_2/K$ in the normalized score by $|\partial_l C|\le\kappa/4$. These errors are zero in self scores.

For the resulting expression denote the current distance parameter by $l$, initially $D_A$. Set
\[
 P=1+z+\kappa l/R,\quad \xi=\tau/R,\quad z'=z+I'\xi,
 \quad b_s=1+\tau w_s/S',\qquad \nu=\kappa n_0.
\]
Divide the score also by $a_r a_s$. Its formula is
\[
 \begin{split}
 &\alpha z\left(\frac{(1+\xi w_r)(1+I\xi)}{P+(I+\nu)\xi}-\frac1P\right)/\xi\\
 &+\gamma b_s z'\left(\frac{(1+\xi w_r)(1+I\xi)}{P+(I+I')\xi}
                              -\frac1{P+(\nu+I')\xi}\right)/\xi\\
 &= I\frac{z(P-1)}{P^2}+w_r\frac zP-\tau\nu\frac z{P^2}
                +E(r,s,l).                                        \tag{5}
 \end{split}
\]
Its derivative in $l$ is bounded in magnitude by $C_\kappa/R$ uniformly for $l\ge0$. To see this, in each difference first subtract the two reciprocals then separate out the change in the numerator. After cancellation of $\xi$ the derivatives in $P$ are bounded, since $P\ge1+z$, $z'\le z+\xi$ and $I,I',w_r,\nu,b_s$ are bounded. Thus replacing $D_A$ by $d$ costs at most $C_\kappa\tau V_2/R\le C_\kappa V_2/K$. Choose $c_Y$ large enough in terms of $\kappa$ to cover both discrepancies. In every comparison we can now use (5) at $l=d$ and drop the comparison of the $Y$ component. Its self score still has to be paid.

The remaining error has bounds
\[
     |E(r,s,d)|\le C_\kappa\tau/r_*,\qquad
     |E(r,s,d)-E(r,r,0)|\le C_\kappa(\tau/r_*) b_* .
\]
For the absolute bound expand each reciprocal at $P$ through the linear term using the remainder $h^2/(P^2(P+h))$ for an increment $h$. Use $z/P\le1$ and $|b_s-1|\le C\tau/r_*$. For the difference it suffices to check $d/R\le1/2$. Then $z$ stays between $1/2$ and $3/2$, $P\ge1$, and $|z-1|+|I'-I|+|w_s-w_r|\le C d/R$. The last two bounds follow from the Lipschitz derivative of $R(r)$ and the formulas for $w_r$. After expansion every remainder is a smooth function on this compact parameter region with an explicit factor $\xi$, since $\tau/S'=\xi/z$. Bounded first derivatives prove the estimate. The term involving $\nu$ costs at most $C_\kappa\tau b_*/K$ in a difference, including the multipliers by (3). For $r\le B$, $w_r\ge B^{-1/10}/100$. For $r\ge B$, $w_r\ge M\tau$. Hence all these difference errors after restoring $a_r a_s$ are $o(w_r b_*)$ uniformly. With direct indicators in (4) the displaced distance would involve $\nu=\kappa$, losing this estimate at late times.

### 3. Canceling the slope in (5)

Let $H_r$ be one up to $2B$, decrease to zero at $3B$ by the cubic ramp specified below, and stay zero. We will use the following elementary sine correction. Given fixed $c>0$, fixed frequency $\omega>0$, and multipliers $b_r$ equal to either $H_r$ or $a_r H_r$, one can add a vector whose score is
\[
         -c b_r b_s\frac{\sin(\omega v_0)}{\omega}+E_1(r,s)
\]
as an upper bound, with equality on the diagonal, $|E_1|\le C\tau$, $|E_1(r,s)-E_1(r,r)|\le C\tau(I b_*^2+w_r b_*+b_*/r_*)$. Here and in similar score statements the error refers to the aligned expression itself.

Use S §4's tapered geometric background $f$ and plane $n(\theta)$ with $\langle S n(\theta),n(\phi)\rangle=\sin(\phi-\theta)/2$, where in an age sequence $S$ is the right shift. Take the state $\sqrt\tau(f+\sqrt{2c/\omega}\, b_r n(-\omega\log R))$, increasing the fixed background if needed. The old entries of $g,p$ are nonnegative decreasing as in S §4. Thus alignment gives an upper bound. Freeze the lag by evaluating the predecessor at the same time before shifting. The frozen score is exactly
\[
 -c b_r b_s\,\sin(\omega v_0)/\omega
   -\tau (2c/\omega) b_r b_s\cos(\omega v_0)
   -\tau\|(S-I_{\rm op})f\|^2/2 ,
\]
where $I_{\rm op}$ denotes the identity. This uses S(14), the orthogonality to the background and the fact that $S$ is an isometry. In particular the term of order $\tau$ that varies with phase is even in $v_0$. For $r<B/2$ and $d/R\le1/2$, $H_r=H_s=1$, $I=1$, so its change costs at most $C\tau(b_*^2+w_r b_*)$ by (3) and $1-\cos v\le v^2/2$. For $r<B/2$ and $d/R>1/2$ the absolute bound suffices. For $B/2\le r\le3B$ use $w_r\ge c'>0$ and the Lipschitz bound, and for $r>3B$ the cosine term is zero.

A lag of $\tau$ in the smooth factors costs $O(\tau/r_*)$ with difference $O(\tau b_*/r_*)$ using the derivative bounds on $\log R$ and the multiplier increments from (3). For the taper take the $C^{1,1}$ ramp with fraction completed $3v^2-2v^3$ at $v=(r-2B)/B$ on $[2B,3B]$. We use this ramp throughout. These assertions follow by writing a difference of increments as the integral of a derivative difference over a length $\tau$, using $|s-r|\le R b_*$ when $b_*\le1/2$ and the absolute bound otherwise. For $a_r$ use its exact one-step recursion and the local bound on $w_s-w_r$ from Section 2. The initial squared norm is $O(\tau)$.

Add this sine correction with $c=1/4$, $b_r=a_r H_r$. Choose a sufficiently large fixed $\omega$, then $\kappa$ sufficiently large in terms of $\omega$. Together with both components in Section 2, the resulting score difference satisfies
\[
   \mathcal F(w,v)-\mathcal F(w,w)
       \le -c_g\left(I b_*^2+w_r b_*\right),\qquad
   |\mathcal F(w,w)|\le C.                                       \tag{6}
\]
In fact the self score is at least $c_g(I+w_r)$ once $M$ is large enough. We give the details of the uniform estimate.

For now omit the difference errors $C_{\kappa,\omega}\tau(I b_*^2+w_r b_*)+o(w_r b_*)$. After dividing by $a_r^2$, the leading expression at the second time is
\[
 \frac{a_s}{a_r}\left[
     I\frac z4\left(1-\frac{(P-2)^2}{P^2}\right)
      +w_r\frac zP-H_rH_s\frac{\sin(\omega v_0)}{4\omega}\right].
                                                                    \tag{7}
\]
Its self value is $I/4+w_r/2$. Set $x=d/R$ temporarily. We have $|z-1|\le x$, $P-2\ge(\kappa-1)x$. For $x\le1/\kappa$ the loss in the $I$ term from the negative square is at least $c I\kappa^2 x^2$, and
$z/P-1/2=(z-1-\kappa x)/(2P)\le-c\kappa x$. The uncanceled linear part of the first term and the sine together are bounded above by
\[
               C_\omega I x^2+C_\omega w_r x .
\]
Indeed when $r<B/2$ we have $I=1$ and $H_r=H_s=1$, so use $\sin(\omega\log z)/\omega=(z-1)+O_\omega(x^2)$. In the other cases where $I$ or $H_r$ is nonzero, $B/2\le r\le3B$, so $w_r$ is bounded below by an absolute positive constant. When neither is nonzero there is no such term. Estimate (3) costs at most $C w_r x$ more. These prove (6) in this range.

For $x\ge1/\kappa$ fix first a large absolute number $P_0$. When $P\le P_0$, $z=1+O(P_0/\kappa)$ and (3) applies. Since $P-2\ge1-1/\kappa$, both positive coefficients at $I,w_r$ are strictly smaller than their self coefficients by absolute amounts for sufficiently large $\kappa$. The sine is $O(P_0/\kappa)$ and occurs only when $I+w_r$ is bounded below. When $P>P_0$, $z/P\le1/P_0+1/\kappa$ since $z\le1+x$, and $a_s/a_r\le2$. Choose $P_0$ and $\omega$ large so (7) is at most half the self value in this range. Here too the sine is absent if $I+w_r$ is small. This proves the asserted estimate with a fixed positive $c_g$, choosing $\kappa$ last among these three constants. Having fixed these constants and $c_Y$, choose $M$ large to cover the $O_{c_Y,\omega}(\tau)$ diagonal costs for $r\ge B$ using $w_r\ge M\tau$. For $r\le B$ we have $I\ge1/2$, so choose $\tau_0$ small enough for the diagonal and the preceding difference errors. Taking $C_0$ large and $\tau_0$ still smaller retains all multiplier bounds. Then $B$ sufficiently large makes all little-oh errors harmless.

### 4. Long backward comparisons

Add a time-only vector $\sqrt{R}\,V(\log R)$ with unit-vector kernel
\[
     K(v)=\frac{2}{1+v^2}-\frac{1}{1+v^2/4}.
\]
Indeed the nonnegative density $e^{-|\omega|}-e^{-2|\omega|}$ on the real line integrates to one and has cosine transform $K$. The corresponding sine and cosine plane realization has bounded derivatives of every fixed order. Add the sine correction of Section 3 with $b_r=H_r$ and $c=1/4-K''(0)>0$. We will scale this entire group by a small constant.

The time-only leading score is
\[
                   I e^{v_0/2}(K(v_0)/2-K'(v_0)).                 \tag{8}
\]
For bounded $v_0$ the error in the score difference is $O(\tau b_*/r_*)$. More explicitly, treat $I\tau$ as the exact radial increment and use the first derivative of the time-only vector in $R$. Its norm is $O(1/\sqrt R)$ and the second derivative norm is $O(1/R^{3/2})$. The Taylor error in the step divided by $\tau$ is $O(I\tau/R^{3/2})$, multiplied by the state **difference**, of norm $O(\sqrt R b_*)$ for bounded $v_0$. The difference in the additional lag at the second time is $O(\tau b_*/\sqrt R)$ since $|I-I'|\le C b_*$ there. For $v_0<0$ arbitrarily large in absolute value the score is bounded, with the same $O(\tau)$ error using $S'\ge r_*$. For $v_0$ large positive, in the Taylor remainder inner product use the explicit correlation. Its second derivative with respect to $R$ has magnitude at most $C\sqrt{S'}R^{-3/2}(1+v_0^2)^{-1}$ after including both radii. Consequently the error there is $O(\tau e^{v_0/2}/(R(1+v_0^2))+\tau)$, smaller than the eventual negative term.

For $r<B/2$ and $|v_0|\le1/4$ the sine cancels the entire first derivative of (8) at zero. Elsewhere, for small $d/R$, a possible linear error is allowed by $w_r b_*$ when either $H_r$ or $I$ is nonzero and $r\ge B/2$. The sine correction itself has the refined difference error proved in Section 3. If $I=H_r=0$ the time-only step vanishes and the age background is orthogonal to all modulations, so the aligned comparison vanishes. At large positive $v_0$ one has $I=1$ and $K(v_0)/2-K'(v_0)\le-c/v_0^2$. Together these estimates give an upper comparison
\[
       C(I b_*^2+w_r b_*)-c\,{\bf1}_{v_0\ge v_*} e^{v_0/4}       \tag{9}
\]
for a fixed large $v_*$. The self score is bounded by $C(I+\tau)$ in absolute value, and the initial squared norm is $O(B)$. Choose a fixed small squared multiplier for this group so that (6) still holds with half the original constants and with the additional negative term of (9) at a fixed reduced scale.

### 5. Two positive age profiles

The remaining components will eventually receive a small common scaling. We specify their scores before this scaling. Set $x=\log(B/r)$, $y=\log(B/s)$. Let $Z_r=Z(x)$ start at one, increase with slope between zero and one on $[0,0.04\ell]$ and be constant elsewhere. Concretely use derivative one except for linear ramps from zero and back to zero of length one at the ends of this interval. Define
\[
 U_r=\exp(-b_0(r/B-1)),\quad
 b_0(q)=\begin{cases}0&q\le0,\\q^2/2&0\le q\le1,\\q-1/2&q\ge1,\end{cases}
 \qquad A_r=U_r Z_r .
\]
Denote the maximum of $A_r$ by $A_f\asymp\ell$. Notice $U_r=1$ throughout the active part $x\ge0$ and $U_r\le C\psi(r)$ for $r\ge B$.

#### Changing the widths after the height has reached its maximum

Let $P_*=100\log(2+\ell/\tau)$ and $m_0=\lfloor0.04\ell/(2P_*)\rfloor$. Define $\lambda(x)$ starting at zero up to $x=0.08\ell$. Over each of $m_0$ consecutive intervals of length $2P_*$, increase by one over the first half with the cubic ramp $3t^2-2t^3$ in its elapsed fraction $t$, and hold constant over the second half. Then stay at $m_0$. Let $p_i(x)$ be the weights of linear interpolation between coordinate vectors at the integers $i=0,\ldots,m_0$ evaluated at $\lambda(x)$. They are $C^{1,1}$ because the velocity vanishes at the joins. There are at most two nonzero weights at each time. If $m_0=0$ the only weight is one. If $m_0\ge1$, necessarily
\[
                           1/\tau\le B^{0.0002}.                   \tag{10}
\]
This small power will be used only for mixed widths.

With $Q(w)=1-1/w$, the first profile at age $j\ge0$ is the sum of
\[
              A_r p_i(x) Q(W_i)^j,\qquad W_i=B^{0.13}4^i.
\]
If $m_0\ge1$ include also the tail $B^{-0.16}U_r Q(B^{0.18})^j$. The second profile has entries
\[
   \sqrt{\tau/2}\, U_r Z_r^{3/4} Q(W(Z_r))^j,\qquad
   W(z_1)=\tfrac12+B^{0.13}\exp(8(\sqrt{z_1}-1))z_1^{3\tau/2},
\]
plus the tail $\sqrt\tau B^{-0.16}U_r Q(B^{0.18})^j$. The leading widths of both profiles lie between $B^{0.13}$ and $B^{0.14}$ for sufficiently large $B$. All old ages, including the dummy labels, are used as in S §4.

#### Justifying alignment and freezing

Write $V_r$ for either profile, with $b_V=1$ for the first and $b_V=\sqrt\tau$ for the second. At the newest coordinate the two words agree. At old ages the entries of $p$ are nonnegative decreasing. Those of $g$ are
$V_{r+\tau}(j-1)-V_r(j)$ for $j\ge1$. They also decrease to zero. With the tail present, the decrease before the lag perturbation is at least
\[
              b_V U_r B^{-0.52} Q(B^{0.18})^{j-1}.
\]
Indeed a geometric term has a decrease of its successive differences equal to its height divided by the width squared at age zero, followed by geometric decay. The lag perturbation is at most
$C b_V U_r \ell^C(\tau/r_*)Q(B^{0.18})^{j-1}$ by the width and height derivatives. This is smaller. For the first profile without a tail there is only one fixed width and the old coefficient is $A_{r+\tau}-Q(W_0)A_r\ge0$ times $Q(W_0)^{j-1}$, by the bound $|(\log A_r)'|\le C/r_*$. This proves the alignment upper bound by rearrangement, first on the largest finitely many entries and then by square summability.

We give detailed error estimates because the comparison is divided by $\tau$ even when $\tau$ is very small. Define $q_r=\min(B,r)$ and $e_r=\tau/r_*$. For derivatives of order $l=0,1,2$ the profiles satisfy, almost everywhere for order two,
\[
    |\partial_r^l V_r(j)|\le C b_V U_r\ell^C q_r^{-l}
                                      Q(B^{0.18})^j.
\]
Use $|\partial_r^l\log W|\le C\ell^C q_r^{-l}$ for $l=1,2$, the same derivative bounds relative to $U_r$ for that factor, and the bounded derivatives in $x$ of $Z,p_i$. The derivatives of a leading geometric power in log width are bounded by a polynomial of degree two in $j/W_i$ times an exponential of rate at least $1/(2W_i)$, dominated by the displayed tail. The first derivatives are locally Lipschitz. A lag increment $V_{r+\tau}-V_r$ therefore has an extra factor $C e_r$ compared with the order-zero bound. In a difference between the times $r,s$ both the profile and the lag increment gain the factor $C b_*$ in these respective bounds, using the larger envelope of the two times. For $d/R\le1/2$ integrate the first or second derivative over $[r,s]$ using $q_s\asymp q_r\asymp R$, and otherwise use the two absolute bounds.

Replace the lagged profile in both $g$ and $p$ by the unlagged one, retaining the shift $S$. The error in the aligned score difference is bounded by
\[
             C \ell^C U_r B^{0.18-0.8} b_* .                     \tag{11}
\]
Indeed subtract the two cross products with the second input differenced, always retaining a factor $U_r$ from the first input, and sum the geometric envelope. Every error has a lag increment canceling the score denominator $\tau$. The self score has the same bound without $b_*$. In particular these errors are $o(\psi(r)b_*)$ and $o(\psi(r))$ respectively, since for $r\le B$ we have $\psi(r)\ge B^{-0.1}$.

#### The frozen cross coefficients

A pair of unit-height terms of widths $a,b'$ in the same profile has frozen cross coefficient **before division by** $\tau$
\[
   \left\langle(S-I)Q(a)^\bullet,(\alpha I+\gamma S)Q(b')^\bullet\right\rangle
       =\frac{b'-a-\tau(a+b')}{2(a+b'-1)} .                        \tag{12}
\]
This follows by summing the old geometric progression including the newest contribution $-\alpha$. Write $z_1=Z_r,z_2=Z_s$ in the next formulas. Up to errors $o(\psi(r)b_*)$ in score differences and $o(\psi(r))$ on the diagonal the sum of the aligned scores is
\[
 \begin{split}
     U_rU_s\,Q_0(z_1,z_2)&+\frac{A_r A_s}{\tau}p(x)^\top J_0 p(y),\\
 Q_0(a,b')&=-\tfrac12 ab'+\tfrac14(ab')^{3/4}
  \left[\tanh\left(4(\sqrt{b'}-\sqrt a)+\tfrac{3\tau}4\log(b'/a)\right)
                         -\tau\right],\\
 (J_0)_{ij}&=\tfrac12-\frac{1}{1+4^{j-i}} .
 \end{split}                                                       \tag{13}
\]
For the first profile at a single fixed width the skew part vanishes exactly, so there is no small denominator left. At mixed widths (10) permits replacing $a+b'-1$ by $a+b'$ with error $O(B^{-0.13+0.0002})$ per coefficient. For the second use the exact ratio of the shifted widths $W-1/2$ in the skew term. The symmetric residual gains $1/(a+b'-1)$. Each dropped tail term has height factor $B^{-0.16}$ with at worst the price in (10). These errors and their derivatives in the second time on the scale $q_s$ are at most $C\ell^C B^{-0.129} U_r$, using bounded log-width derivatives of the rational coefficients. Differencing proves the stated estimates, including the case of equal lengths.

### 6. The directional bounds and the assigned height

For $a,b'\ge1$ put $v=|b'-a|$. The compensation in (13) yields the absolute-constant estimates
\[
 Q_0(a,b')-Q_0(a,a)\le
 \begin{cases}
    C\min(1,v^2),& b'\ge a,\\
    C(v^2+v^3),& b'<a .
 \end{cases}                                                       \tag{14}
\]
To prove these, let $t=\sqrt{b'}-\sqrt a$, $p=(b'/a)^{3/4}$ and $l=\log p$. Multiply the left side by $4a^{-3/2}$. This gives
\[
       -4t-2t^2/\sqrt a+p\tanh(4t+\tau l)-\tau(p-1).
\]
For $|t|\le1$, $|l|+|p-1|\le C |t|/\sqrt a$. Indeed $1+t/\sqrt a\ge1/2$ in the negative case since $\sqrt{b'}\ge1$. The last two terms differ from $\tanh(4t)$ by at most $C t^2/\sqrt a$. To see the cancellation, subtract $\tau p l$ from the change of the hyperbolic tangent times $p$, using $|\tanh'(z)-1|\le z^2$, and note $|pl-p+1|\le C l^2$. The term $(p-1)\tanh(4t)$ has the same allowed error. For positive $t\le1$, $\tanh(4t)-4t\le-c t^3$ by integrating $\tanh^2$, and for $|t|\le1$ its absolute value is at most $C|t|^3$. Thus the positive-direction upper bound is $C(\sqrt a t)^2-c(\sqrt a t)^3$, giving the first line in this range. The other direction uses $\sqrt a|t|\le v$. If $t\ge1$, the positive cross term is at most $(ab')^{3/4}/4$ while the symmetric difference costs $a(b'-a)/2$. Their ratio is at most $\sqrt{1+t}/(2t)<1$. The remaining $-\tau$ difference is nonpositive. For $t<-1$ use $v\ge\sqrt a$ and the bound $C(av+a^{3/2})$. This proves (14).

Consequently the normal part $U_r U_s Q_0(Z_r,Z_s)$ of (13) has score difference at most
\[
  C\left(I b_*^2+w_r b_*+
                      {\bf1}_{v_0\ge1}(1+v_0^3)\right).            \tag{15}
\]
For $r,s\le B$ this follows from (14), since $Z$ is 1-Lipschitz in log time. If $r\le B<s$, the term from the change in $U$ is bounded by $C(1-U_s) Z_r^2$. For $r\ge B/2$ this costs at most $Cw_r b_*$, and for $r<B/2$ use $Z_r\le1+v_0$ and $b_*=1$. The term controlled by (14) has the same bound as for $s=B$. If $r>B$ then $Z_r=1$. For $s\le B$, $Q_0(1,Z_s)\le0$ by the magnitude of its first term. The diagonal subtraction is $O(U_r^2)$, sufficient when $b_*$ is bounded below. When $b_*$ is small, both $Z_s-1$ and $1-U_r$ are $O(b_*)$ and $w_r$ is bounded below. If both times exceed $B$, use $|U_r-U_s|\le C b_*$ and $U_r\le C\psi(r)$. These prove (15), also for the short interval near $B$ where $I$ can differ from one.

Assign the physical height
\[
                          h_0(r)=\tfrac3{10} A_f^2\lambda(x).      \tag{16}
\]
For $s<r$ the second term of (13) is at most $(h_0(s)-h_0(r))/\tau$. Indeed the phase is nondecreasing and $(J_0)_{ij}\le(3/10)(j-i)$ at $j\ge i$. This is equality at distance one and the bound at larger distances follows from $|(J_0)_{ij}|\le1/2$. For phases in separate ordered intervals interpolate this inequality. Within a common unit phase interval the skew form equals $3/10$ times the phase difference. Also $A_r A_s\le A_f^2$.

If $s>r$ and $v_0<P_*$, a nonzero phase change involves only a single ramp and both times have maximum amplitude. To see this when $m_0\ge1$, note that $P_*\le0.02\ell$, the ramps are separated by gaps of length $P_*$ and the first ramp starts $0.04\ell$ after the end of amplitude growth. A time above $B$ would give $v_0\ge0.08\ell$ if the phase had changed. Thus the physical difference in (16) equals the skew contribution before the division by $\tau$. When $v_0\ge P_*$ bound the whole extra cost by $C\ell^3/\tau$. This is $o(e^{v_0/4})$ uniformly by the definition of $P_*$. The exceptional case is absent when $m_0=0$.

### 7. Paying for self products

The two profiles have squared initial norm at most $C B^{0.18}\ell^C=o(B)$ by geometric summation. Their combined self score is bounded in absolute value by $C(U_r^2 Z_r^2+o(\psi(r)))$ by (11)–(13). For their assigned height and this cost add a single positive coordinate $c_r$ on the same mesh, starting at the terminal end, with
\[
 \begin{split}
    c_{r_*}&=C_*\sqrt B,\qquad c_{r+\tau}-c_r=\tau P_r/\sqrt B,\\
    P_r&=U_r Z_r^2+{\bf1}_{m_0\ge1}\frac{\ell^3}{\tau}\,
                       \chi(x).
 \end{split}                                                       \tag{17}
\]
Here $\chi$ is zero through $0.05\ell$, linear to one at $0.06\ell$ and one thereafter. In particular it is one whenever the height in (16) is positive. The sum of $\tau P_r$ is $O(B)$, by the integral of $(1+\log(B/r))^2$ up to $B$, exponential decay above $B$, and $B^{0.95}\ell^3/\tau=o(B)$ for the second term by (10). These integral comparisons also follow by monotonicity and the maximum summand bound. Thus the initial squared norm is $O(B)$ and the self score of this coordinate is at least $C_* P_r$. Take $C_*$ large enough that it pays both $h_0(r)/\tau$ and the leading profile self cost. The $o(\psi(r))$ term can be paid by the positive self score of (6).

Its score comparison is
\[
           \frac{P_r}{\sqrt B}(c_s-c_r)
                    +\frac{\gamma\tau P_r}{B}(P_s-P_r).           \tag{18}
\]
It is nonpositive forward, since $P_r$ is nonincreasing in $r$ and $P_s-P_r\le P_s\le\sum_{j=s,s+\tau,\ldots,r-\tau}P_j$ there. Backward the second term is nonpositive and the first is at most $P_r B^{-1}\sum_{j=r,r+\tau,\ldots,s-\tau}\tau P_j$.

For backward $r\ge B$, $P_r=U_r$, and this bound is $O(\psi(r)b_*)$. For $r<B$, first ignore the $\chi$ term. If $s-r\le r$, bound by $C(1+\log(B/r))^4(r/B)b_*\le C\psi(r)b_*$. When $s-r>r$, write $x=\log(B/r)$. If $s\le B$, the upper bound is at most $C(1+x)^4 e^{v_0-x}$. As $0\le v_0\le x$, this is $O(1+v_0^4)$ by absorbing powers of $x-v_0$ into the exponential. For $s>B$ the total sum bound gives $C(1+x)^2$ and $v_0\ge x$. These estimates cost at most the right side of (15) with a fourth-degree polynomial replacing the cubic.

Finally if the $\chi$ term matters then $r\le B^{0.95}$, and $P_r\le C\ell^3 B^{0.0002}$. For $s-r\le r$ the preceding local bound $C P_r^2 (r/B)b_*$ is $O(\psi(r)b_*)$ since $\sqrt{r/B}\le B^{-0.025}$. For $s-r>r$, $s\le B^{0.98}$ the bound $P_r^2 s/B$ is $o(1)$, with $I=b_*=1$. For $s>B^{0.98}$ one has $v_0\ge0.03\ell$, so $C P_r=o(e^{v_0/4})$. This proves all estimates needed for (18).

### 8. Assembly

Scale the profiles in Section 5 and the coordinate (17) together by $\sqrt\sigma$ for a small fixed $\sigma>0$. Set $h(r)=\sigma h_0(r)$. Equation (6) retained half of its strength after (9), with an additional fixed negative exponential for large $v_0$. The positive comparison costs in (11)–(18) after subtracting the assigned difference are absorbed by taking $\sigma$ small. Indeed a fixed polynomial in $v_0$ is bounded by a constant times the exponential for $v_0\ge v_*$, and for $1\le v_0\le v_*$ one has $I=b_*=1$ for all sufficiently large $B$. The other costs are constant multiples of $I b_*^2+w_r b_*$. All errors vanish at identical words and their aligned forms are valid for any common last letter. The self estimates of Sections 3, 4 and 7 then give (2).

The initial squared norm is $O(B)$. For words of lengths $k$ and $k+1$ the newest coordinate of the first profile's step has absolute size at least $\sqrt\sigma A_f\gtrsim\ell$. The phase has reached $m_0$. By S(11) the prescribed losses are at least $c\ell^2(1+m_0)$ and the squared gradient norms at least $c\ell^2$. Since
\[
             1+m_0\asymp 1+\frac{\ell}{\log(2+\ell/\tau)}
                       \asymp J ,
\]
these are the required orders before normalization. For each visited label delete its update and evaluate after the others, appending that label for the interpolation argument. For an unvisited label append it directly. By S(3) the mean squared difference from the actual output over the visited labels or all labels is at most $C B/(\tau k)=O(\tau)$. The Lipschitz bounds on the gradients and square roots of loss from S §3 transfer the lower bounds to the common output for sufficiently large $D$. Now scale the starting radius as in S §8. Since $B\asymp D$ and $1/\eta\asymp\beta$, the all-distinct lower bounds follow. The event of no repeated label has probability at least one half when $n\ge k^2$, proving (1).

The use of scalar growth from skew interactions, the history interpolation setup and Gaussian features build on [Zhong and Zhou, Appendix A](https://arxiv.org/pdf/2611.14811v2#page=28). The comparison here also uses the finite age identities from S §4 and the growing-width compensation idea of Part P. For this version, the doubled decay length in Section 2 and the even phase term in Section 3 remove the previous horizon restriction. The claim concerns the full smooth convex class with unrestricted dimension. It implies no matching lower bound for quadratics or projections separately.
