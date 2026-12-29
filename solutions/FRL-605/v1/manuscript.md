# A price for forgetting a group of portfolio returns

## 1. Which portfolio question?

At round $s$ choose $p_s$ in the interior of the $d$-asset simplex. After observing any nonzero $x_s\in[0,\infty)^d$ set $y_s=x_s/(p_s^\top x_s)$ and $z_s(u)=y_s^\top u$. The regret against a fixed $u$ through round $T$ is $\sum_{s\le T}\log z_s(u)$. If a comparator has zero wealth its regret is $-\infty$.

[Van Erven, van der Hoeven, Kotłowski and Koolen](https://proceedings.mlr.press/v125/van-erven20a/van-erven20a.pdf#page=2) explicitly ask about a particular log-barrier FTRL rule. [Zimmert, Agarwal and Kale](https://proceedings.mlr.press/v178/zimmert22a.html) report a negative result for that rule. The catalogue asks the wider existence question. **With exact logarithms and exponentials as additional primitives, [Jouanne, Santoni and Scullin, Theorem 1.1](https://arxiv.org/pdf/2612.38058#page=3) (JSS) already obtain the target regret with horizon-independent work.** Their §§15–16 give variants keeping $O(d^2)$ rounds individually, with $O(d^3)$ real storage and $O(d^5)$ arithmetic operations and comparisons plus $O(d^3)$ log or exponential evaluations per round. We distinguish their model from the field-only version in §9. Here the target is the linear count of individually kept returns in [JSS §1.3 and Remark 11.13](https://arxiv.org/pdf/2612.38058#page=64).

**First theorem.** A deterministic anytime rule with regret $O(d\log(T+d))$ keeps at most $8\cdot 2^{60}d+1$ groups at any time. Each group has a fixed number of quadratic summaries regardless of its size. Every singleton counts as an individually kept return. After a merge the algorithm never accesses a member separately. The algorithm takes $O(d^3)$ real registers in total and $O(d^8\log^2(2d))$ operations per round in the worst case, including arithmetic, comparisons and real exponentials. All constants are absolute.

The second theorem in §9 gives $O(d^5\log^2(2d))$ worst-case time using only real arithmetic and comparisons. Both counts include temporarily held groups. There is also the incoming vector. The cubic register bound is **unchanged** from JSS §15. The work bound and constants are large. This is neither a quadratic total storage bound nor a finite precision guarantee.

The starting points are the volume regularizer of [Jézéquel, Ostrovskii and Gaillard](https://arxiv.org/abs/2209.13932) and the merged quadratic, soft restarts, tangent comparison and inexact optimization in JSS §§8–11, 15. Our modification lets a group negotiate its own weight in the determinant. Even a high rank group then costs little to discount. A cut estimate controls numerical progress in these extra variables. Separating a simultaneous change of the losses from successive changes of the determinant prevents a large movement when many groups reach their thresholds together.

## 2. State, objective and rule

Handle $d=1$ by always holding the sole asset. Fix $d\ge2$, $D=d-1$ and any fixed basis matrix $A$ of the zero-sum subspace, for example the columns $e_i-e_d$ for $1\le i<d$. All portfolio displacements below are tangent. Norms and inverse forms of positive matrices on that space are in this basis. Write $R(v)=-\sum_i\log v_i$. Use
\[
 \eta=1/4,\quad \theta=1/16,\quad E=2^{-16},\quad
 \mu=2^{16},\quad a=2^{60},\quad \lambda=2^{120},\qquad
 \tau=1/a+1/(100a^2d).
\]
The constants $H=2^{200}d$ and $K=2^{32}$ will specify an iteration count. No parameter depends on the horizon.

The loss polynomial $Q$ starts at zero. In the analysis it is a sum of univariate quadratics $q_s(z_s(v))$. On insertion add
\[
 q_s(z)=-(z-1)+\eta(z-1)^2/2.
\]
Each row starts with weight $\pi_s=1$ and anchor $b_s=1$. A group $g$ has
\[
 C_g=\sum_{s\in g}\pi_s y_s y_s^\top,\qquad
 U_g(v)=\sum_{s\in g}\pi_s(z_s(v)-b_s)^2.
\]
Keep the matrix and the coefficients of the polynomial, with no list of the summands. A second matrix $B_g$ equals $C_g$ except while volume updates are queued. The objective and metric are
\[
 \begin{split}
 M(v)&=A^\top\big[\lambda\,{\rm diag}(v_i^{-2})+\eta\sum_g C_g\big]A,\\
 N(v,t)&=A^\top\big[\lambda\,{\rm diag}(v_i^{-2})+\eta\sum_g e^{t_g} B_g\big]A,\\
 V(v,t)&=\log\det N(v,t)-\tau\sum_g t_g,\\
 F(v,t)&=Q(v)+\lambda R(v)+\mu V(v,t),\qquad t_g\le0 .
 \end{split}
\]
Write $\ell_g={\rm tr}(N^{-1}\eta e^{t_g}A^\top B_g A)$. Initially play the uniform portfolio with no groups. By symmetry and convexity it minimizes the empty objective (a coordinate permutation only changes the tangent basis by a determinant of absolute value one). Keep a feasible pair $(p,t)$. A correction, defined in §4, updates that pair.

In each round do the following, with a deterministic order and tie rule throughout.

1. Play $p$, insert the row in a new singleton with $B=C$ and new log weight zero, and correct.
2. If there are more than $8ad$ groups, merge two with $\ell_g\le\tau/4$ and $t_g=0$. Add their $C,B,U$, keep the single log weight zero and leave $Q$ unchanged. Correct.
3. Set each group's within-round counter $k_g$ to zero. Repeat the following tests in order until both fail.
   * If any $U_g(p)\ge E\,2^{k_g}$, reset **all** such groups simultaneously. For each subtract $(1-\theta)\eta (v-p)^\top C_g(v-p)/2$ from $Q(v)$, set $C_g\leftarrow\theta C_g$, replace $U_g(v)$ by $(v-p)^\top C_g(v-p)$ using the new matrix, increment $k_g$, and queue one volume update for $g$. Keep $B_g$ fixed. Correct once for the batch.
   * Otherwise, if any volume update is queued, take one for a single group, replace $B_g\leftarrow\theta B_g$ and correct.

A reset in the analysis multiplies each affected weight by $\theta$ and sets the anchor to $z_s(p)$. Queues need just a count per group. When the loop exits $B=C$. The portfolio Hessian of $Q$ on the tangent space always equals $\eta A^\top(\sum C_g)A$.

## 3. Conditioning without a return bound

Fix a configuration with $m\le 8ad+1$ groups, even with pending updates. A minimizer $(w,t^*)$ exists. Indeed $Q$ is bounded on the closed simplex, $R$ diverges at its boundary, $\log\det N$ is bounded below by the barrier matrix alone and $-\tau\sum t_g$ tends to infinity if any log weight tends to $-\infty$. Denote the minimum by $\Psi$ and call $F-\Psi$ the gap.

For analysis split $N$ into rank-one terms using any decomposition of each positive semidefinite $B_g$. Cauchy–Binet expresses $\det N$ as a sum over bases. Normalize the nonnegative summands by their sum. Let $X_g$ count terms selected from group $g$, with $D_i$ the indicator of a selected barrier row. Put $P_g=N^{-1/2}\eta e^{t_g}A^\top B_g A N^{-1/2}$, and use the same normalization for the separate barrier terms. The matrices sum to the identity. Differentiating the log determinant in independent log multipliers gives the following facts.

* Each category has expected count $\operatorname{tr}P_i$. In particular $\partial_{t_g}F=\mu(\ell_g-\tau)$, $\ell_g\ge0$, $\sum_g\ell_g\le D$.
* The covariance of the counts is a graph Laplacian with weights $\operatorname{tr}(P_iP_j)\ge0$ between distinct categories. Indeed a mixed derivative is $-\operatorname{tr}(P_iP_j)$ and row sums vanish since the total count is $D$. Its quadratic form at $q$ sums the weight times $(q_i-q_j)^2$ over unordered edges. It is at most $2\sum_i\operatorname{tr}(P_i)q_i^2$.
* In portfolio direction $h$ and log direction $q$ the second derivative of $V$ is
\[
 2\sum_i \mathbb E D_i(h_i/v_i)^2+
 \operatorname{Var}\left(\sum_g X_g q_g-2\sum_i D_i h_i/v_i\right).
\]
Here $h_i$ are ambient components and $\|h\|_{M(v)}$ uses the coordinates of the displacement in $A$.

Thus $F$ is convex. By $\operatorname{Var}(U-W)\ge\operatorname{Var}(U)/2-\operatorname{Var}(W)$ and the Laplacian bound, the negative term costs at most $8\mu\sum_i(h_i/v_i)^2$. Consequently
\[
 F''[(h,q)]\ge \tfrac12\|h\|_{M(v)}^2+
                \tfrac\mu2 \operatorname{Var}\Big(\sum_g X_g q_g\Big).                 \tag{1}
\]
We also have $F''\ge \|h\|_{M(v)}^2$ directly. No relation between $B$ and $C$ was needed.

Write $r^2=\|v-w\|_{M(w)}^2+\|t-t^*\|_2^2$. We claim
\[
 F(v,t)-\Psi\ge H^{-2}\min(r^2,r).                                      \tag{2}
\]
For $r\le1$ all barrier and group multipliers along the segment from the minimum change by factors between $1/3$ and $3$, using $|v_i-w_i|/w_i\le1/\sqrt\lambda$. For any subset $S$ of groups the cut out of $S$, including edges to barrier terms, equals
\[
 \operatorname{tr}(P_S(I-P_S))=\operatorname{Var}\Big(\sum_{g\in S} X_g\Big),\qquad P_S=\sum_{g\in S}P_g .
\]
It stays at least $1/81$ times its initial size. Indeed the ordered generalized eigenvalues of the unnormalized contribution of $S$ against $N$ are at least $1/9$ times their initial values by the min-max principle. The same holds for the complementary eigenvalues in reverse order by using the complement including the barrier. Multiply and sum.

Put $\nu=1/(100a^2d)$. For every integer $1\le j\le 8ad+1$ the distance from $j\tau$ to the nearest integer is at least $j\nu$. If $a$ divides $j$ this is equality. Otherwise the unperturbed distance is at least $1/a$ while $j\nu<1/(10a)$. At the minimum $\ell_g\le\tau$ and equality holds for $t_g^*<0$. Call a group strict if $\ell_g<\tau-\nu/2$ there. Any set of $j$ other groups has expected count within $j\nu/2$ of $j\tau$. For an integer random variable of mean $k+f$ with $k$ integral and $0\le f<1$, the variance is at least $f(1-f)$ by expanding $(X-k)(X-k-1)\ge0$. The cut of this set is therefore at least $j\nu/4$ at the minimum and at least $j\nu/324$ on the segment.

For $q=t-t^*$ extend the values by zero on barrier nodes. Let $b$ be the maximum $|q_g|$ over strict groups (zero for an empty set). The first derivative at the minimum along this segment is at least $\mu\nu b/2$ by the sign constraint at strict groups. Order $u_g=(|q_g|-b)_+$ decreasingly, append a zero and put $\delta_j=u_j-u_{j+1}$. Taking absolute values and truncating cannot increase edge differences. On each edge the square of the sum of crossed gaps dominates the sum of their squares. If $\delta_j>0$ the top $j$ contain no strict group. Hence
\[
 \operatorname{Var}\Big(\sum_g X_g q_g\Big)\ge (\nu/324)\sum_j j\delta_j^2,\qquad
 \|q\|^2\le 2mb^2+2m\sum_j j\delta_j^2 .
\]
The second estimate uses Cauchy–Schwarz on each tail of gaps. Integrate (1) with weight $1-s$ along the segment, use $b\le1$ and $M(v_s)\succeq M(w)/3$. This gives at least $\|v-w\|_{M(w)}^2/12$ plus $\mu\nu\|q\|^2/(2592m)$ when $m>0$. These coefficients exceed $H^{-2}$. Convexity along rays proves (2) for $r>1$. This also shows uniqueness.

We will often use the stronger portfolio estimate. Put $b_v=\|v-w\|_{M(w)}$. Regardless of $t$,
\[
 F(v,t)-\Psi\ge\tfrac18\min(b_v^2,b_v).                              \tag{3}
\]
For $b_v\le1$ integrate $F''\ge\|h\|_{M(v_s)}^2$ as before. For larger $b_v$ apply convexity at distance one along the joint segment. In particular for gap $g\le 2^{-34}$ the portfolio is within $3\sqrt g$ of $w$ in that norm, and its metric and $M(w)$ differ by factors at most two. Two such points with gaps at most $g$ differ by at most $9\sqrt g$ in either metric.

## 4. Fixed work for a relative error reduction

A correction starts with gap $g\le 2^{-34}$ and reduces it to at most $H^{-40}g$. It does not query the gap or the optimum. Repeat the following step $2^{12}KH^4\lceil\log_2 H\rceil$ times. Minimize
\[
 \nabla F(v,t)\cdot(h,q)+\tfrac K2(\|h\|_{M(v)}^2+\|q\|_2^2)
\]
over tangent $h$ and $t+q\le0$, and add the resulting displacement. This is one linear solve and scalar clipping.

To verify the step, at any point of gap at most $2^{-34}$ one has $\ell_i\le1$. Decreasing a single $t_i$ by $\log 2$ drops the log determinant by at least $\ell_i/2$ since $\log\det(I-P_i/2)\le-\operatorname{tr}P_i/2$. The linear price is $\tau\log 2$, so a larger trace is impossible. In the box $\|h\|_{M(v)}\le1,\ \|q\|_\infty\le1$ all traces of groups are then at most nine by the same matrix comparison as in §3. Throughout that box the Hessian is bounded above by $K$ in the fixed metric $M(v)\oplus I$. Indeed the variance formula and Laplacian bound give at most
\[
  3\|h'\|_{M(v)}^2+
  \mu\left((54/\lambda)\|h'\|_{M(v)}^2+36\|q'\|_2^2\right)
\]
on any test direction $(h',q')$. Moving half a portfolio unit in the direction of steepest decrease is feasible by the barrier and gives $\|\nabla_v F\|_{M(v)^{-1}}\le K/4+2g$ by Taylor's inequality. Each log derivative is bounded by $\mu$. Thus the computed step belongs to the box, stays interior in the portfolio and cannot increase the gap.

By (2) and (3) the squared distance to the optimum in the current metric is at most $2H^4g$. In the model minimized above compare to the displacement a fraction $1/(4KH^4)$ of the way to that optimum. By convexity this gives a decrease of at least $g/(8KH^4)$. Iteration gives the claimed relative factor.

Finally set all log coordinates with current trace at most $\tau/3$ simultaneously to zero. This does not increase the gap. Indeed at gap $\le H^{-40}$, (2) gives distance at most $H^{-19}$ from the optimum. Each multiplier of $N$ then differs from its optimal value by a factor between $0.99$ and $1.01$, hence each selected group has optimal trace below $\tau$ and optimal log coordinate zero. The segment of rounding satisfies the same comparison, so along it all selected derivatives are nonpositive. In the resulting pair any group with $\ell_i\le\tau/4$ has $t_i=0$, since its pre-rounding trace was at most $\tau/3$. At the exact minimum its trace is at most $5\tau/16$ and its log coordinate also vanishes. These facts follow by bounding each trace ratio by the ratio of the upper and lower matrix factors, or directly by the corresponding one-sided inequalities at zero trace.

## 5. Accounting for a changing minimum

Each operation below starts with gap $g\le H^{-20}$, and is followed by a correction. The provisional gap refers to the same portfolio and inherited log coordinates before correction. We prove the bounds on it along with this starting invariant, which is exact initially.

**Insertion.** Write $I=\Psi_{\rm new}-\Psi$ and $J=I+g$. In this operation $B=C$ in the old state. Write $y$ for the normalized return, $Y=A^\top y$,
\[
 L=Y^\top M(p)^{-1}Y,\qquad L(v,t)=Y^\top N(v,t)^{-1}Y .
\]
Here $L\le L(p,t)\le 1/\lambda$ since $N\preceq M$ and the barrier gives the inverse form at most $\sum_i(p_i y_i)^2/\lambda\le1/\lambda$. With new coordinate $s\le0$ the difference of objectives is
\[
 -(z(v)-1)+\tfrac\eta2(z(v)-1)^2+
 \mu\big[\log(1+\eta e^s L(v,t))-\tau s\big],                         \tag{4}
\]
where $z(v)=y^\top v$. At the current pair and $s=0$ this costs at most $\mu\eta/\lambda$.

The new minimizer $(v,t',s')$ satisfies $\|v-w\|_{M(w)}<1$ for the old minimizer $w$. On the boundary the old gap is at least $1/8$ by (3), the determinant change with its price is nonnegative, and $|z(v)-1|\le3\sqrt L$ by the metric comparison at $p$. This excludes that boundary and the exterior by convexity along the segment from the current point. Inside, $z(v)\le2$ so $L(v,t')\le4/\lambda$ by the barrier. The derivative in (4) with respect to $s$ is strictly negative, proving $s'=0$.

Put $e=F(v,t')-\Psi$ and $l=L(v,t')$. Inside the ball $M(v)\preceq 8M(p)$, so $l\ge L/8$. By (3) and the metric comparison
\[
 |z(v)-1|\le5\sqrt L(\sqrt e+\sqrt g)\le (e+g)/2+25L .
\]
As $\eta l<1$, (4) yields
\[
 I\ge (e-g)/2-25L+\mu\eta l/2,\qquad
 J\ge(e+g)/2+\mu\eta l/4.                                                \tag{5}
\]
In particular $0\le J\le 2g+\mu\eta/\lambda$. The provisional gap is at most $2g+\mu\eta/\lambda\le2^{-34}$. We also need it at most $H^4 J$. This holds immediately if $J\ge H^{-4}$. Otherwise $e,g\le2H^{-4}$ by (5), so (2) places both old pairs within $2/H$ of the old optimum. Hence $L(p,t)\le4l$ by the relative matrix comparison. The provisional gap is at most $2g+4\mu\eta l\le20J$, as needed even for $J=0$.

**Merge.** When $m>8ad$, at most $4D/\tau$ groups have trace greater than $\tau/4$. There are at least two eligible groups by §4. At the exact minimum both logs are zero and the sum of their traces is strictly below $\tau$. Restricting to identical log weights gives precisely the merged determinant, with one linear price removed. At the old optimum the new derivative in this coordinate is $\mu(\ell_1+\ell_2-\tau)<0$ at zero. Other first derivatives are unchanged. Convexity proves the same minimum with the same value. The current value is unchanged too, so the provisional gap is $g$.

**Simultaneous soft reset.** Let $\|h\|_S^2=\eta\sum_{g\text{ reset}}h^\top C_g h$ with matrices before the reset. The old gap at any pair is at least $\|v-w\|_S^2/2$ by the quadratic curvature alone. Since
\[
 (1-\theta)\|v-p\|_S^2
 \le \|v-w\|_S^2+(1-\theta)\|w-p\|_S^2/\theta ,
\]
the minimum drops by at most $15g$. This is the square estimate of JSS Lemma 15.3 applied only to losses. The provisional gap is at most $16g$ since the current value stays fixed, regardless of the number of simultaneous resets.

**One volume update.** Substitute $t_g+\log\theta$ in the old objective to reproduce the new determinant. This is feasible and changes the price by $c=\mu\tau\log(1/\theta)<2^{-40}$. Thus the minimum drops by at most $c$. The current value cannot increase. The provisional gap is at most $g+c$.

Every provisional gap is at most $2^{-34}$, so the correction restores the invariant. By (3) the complete change of portfolio in each operation has norm at most $9\cdot2^{-17}$ in the new metric at the pivot. In particular its norm in each new $C_g$ is at most $\sqrt E/4$ since $M$ includes that form with factor $\eta$. No assumption on the number of operations has been used.

## 6. How many corrections can a round require?

Consider any finite prefix of the cleaning loop in one round. If it has made $n$ individual group resets, there have been at most $n$ batches and at most $n$ volume updates. Let $r$ be the largest counter. If $r\ge2$, follow a group from immediately after its $(r-1)$st reset, before correcting, until its $r$th. Its $C_g$ is fixed in this interval and $U_g$ is squared distance from that pivot in this seminorm. The triggering distance and §5 imply
\[
 \sqrt E\,2^{(r-1)/2}\ \le\ 2n\sqrt E/4,\qquad n\le m r .
\]
In particular $r=O(\log(2+m))$, since $r\le2^{r/4}$ for $r\ge16$. This bound holds for every prefix. The loop must terminate with $O(d\log(2d))$ operations of §5 per round including insertion and the possible merge. This explains the rising thresholds. Repeated demands on the same group require increasingly large motion in its current metric.

For a fixed row with $h$ previous resets at the end of a horizon, let $A_j$ be its ratio minus one at reset $j+1$ for $0\le j<h$, and let $A_h$ be its ratio minus one at the final **exact** minimizer. Set $A_{-1}=0$. We have
\[
 \theta^{j/2}|A_j-A_{j-1}|\le 2\sqrt E\,2^{j/2}.                      \tag{6}
\]
Indeed the left side is the absolute weighted distance to the row's current anchor. At a failed trigger test for its group the distance is below $\sqrt E\,2^{k_g/2}$, where $k_g\le j$. At a reset the new distance is zero. Any correction increases the distance from the updated anchor by at most $\sqrt E/4$, since the single weighted square is one term of the group form. Simultaneous testing ensures at most one move between tests within the loop. From the last failed test to the first test next round there are at most two moves, for insertion and merger. The merger retains the individual anchors, even when the new group energy is large. Newly inserted rows start at distance zero. At the end the extra displacement to the exact minimum has norm in $C_g$ at most $6H^{-10}$ by (3). This proves (6) including at a round boundary where the previous counter can exceed the new one.

## 7. Paying for every discount

For a finite horizon let $n_R$ count group resets. This also counts volume updates. Sum the starting gaps of all operations of §5 into $G$. The initial gap is zero. The relative reduction in §4 and the provisional bounds give
\[
 G\le H^{-36}\sum_{\rm insertions}J+16H^{-40}G+H^{-40}c n_R .
\]
Summing changes of the minima and using $J\ge0$ gives
\[
 \Psi_{\rm end}\ge \Psi_0+\sum_{\rm insertions}J-15G-c n_R
                    \ge \Psi_0-2c n_R .                               \tag{7}
\]
In particular there is no fixed error payment for inserting an almost uninformative return.

Consider the tangent line of a final row polynomial at the exact minimizer. Write $p_j'=(1-\theta)\theta^j$ for $j<h$ and $p_h'=\theta^h$. These weights sum to one. The line is the mixture with weights $p_j'$ of the tangents of the initial quadratic at $1+A_j$. Indeed each reset replaces a fraction $1-\theta$ of the remaining initial quadratic by its tangent at the reset point and leaves old lines unchanged. Put
\[
 \bar A=\sum_j p_j' A_j,\quad S=\sum_j p_j' A_j^2,\quad
 \chi=1-\eta\bar A.
\]
Since the tail mass from $j$ is $\theta^j$, (6) gives
\[
 |\bar A|\le\sum_{j=0}^h\theta^j |A_j-A_{j-1}|
 \le 2\sqrt E/(1-\sqrt{2\theta})<1/4 .
\]
Thus $1/2\le\chi\le2$. The line is $L_s(z)=-\chi(z-1)-\eta S/2$. The inequality $-\log z\ge1+\log\chi-\chi z$ and $\log(1-u)+u\ge-u^2$ for $|u|\le1/2$ give
\[
 -\log z-L_s(z)
 \ge\eta S/2-\eta^2\bar A^2\ge \eta S/4,\qquad z>0.                    \tag{8}
\]
The scalar logarithm estimate follows by differentiating on either side of zero. Also
\[
 \sum_{j=0}^h \theta^j(A_j-A_{j-1})^2
 \le 2(1+\theta)\sum_{j=0}^h\theta^j A_j^2\le3S.
\]
Sum (8) over rows. Each triggering $U_g$ is exactly the sum of the corresponding reset terms on the left of this last inequality, and is at least $E$. Hence every interior comparator satisfies
\[
 -\sum_s\log z_s(u)\ge\sum_s L_s(z_s(u)) + \eta E n_R/12.             \tag{9}
\]
Here $\eta E/12>2c$. The proof uses the accumulated slack of individual tangents as in JSS Lemma 10.4. No row histories are consulted by the algorithm.

## 8. Final bound and resources

First bound the size of the normalized returns for analysis, without any lower bound on the input. At the exact final optimum $(w,t^*)$ write
\[
 X=\sum_s\chi_s z_s(w)+\lambda d+2\mu D .
\]
All ambient portfolio gradient coordinates of $F$ are equal since the simplex optimum is interior. Their negatives are
\[
 \sum_s\chi_s y_{si}+\lambda/w_i+2\mu\,\mathbb E D_i/w_i .
\]
The common value is at most $X$ by averaging with $w_i$. Thus $1/w_i\le X/\lambda$ and $y_{si}\le 2X$. In particular, for $v=w$ or for any $v_i\ge1/[d(T+1)]$,
\[
 V(v,t^*)\le V(v,0)\quad\text{when }v=w,\qquad
 V(v,0)\le O(d\log((T+d)X)).
\]
The second bound follows by bounding the trace before restriction by $\lambda\sum_i v_i^{-2}+\eta\sum_s\|y_s\|_2^2$ and using $\|A\|^2\le d$ for the indicated difference basis. We use that basis throughout. At the tangency point (8), or its first supporting-line estimate, gives $\chi_s z_s(w)\le1+\log\chi_s-q_s(z_s(w))$. Indeed $1+\log\chi_s-\chi_s z-L_s(z)\ge\eta S/4$ for all $z$. Thus
\[
 X\le 2T-\Psi_{\rm end}+\lambda R(w)+\mu V(w,t^*)+\lambda d+2\mu D .
\]
By (7), $\Psi_0\ge0$, $n_R=O(Td\log(2d))$ and $R(w)\le d\log X$, this implies $X\le\operatorname{poly}(T+d)+O(d\log X)$. Therefore $X$ is polynomially bounded, for example by $\log X\le2\sqrt X$ and completing the square.

By convexity the function $\sum_s L_s(z_s(v))+\lambda R(v)+\mu V(v,t)$ has its minimum at $(w,t^*)$. Its value and first derivatives there agree with those of $F$. At $\bar u=(Tu+\mathbf 1/d)/(T+1)$ and log weights zero, (7) and (9) imply
\[
 \sum_s\log z_s(\bar u)
 \le\lambda R(\bar u)+\mu V(\bar u,0)-\Psi_0+
              (2c-\eta E/12)n_R
 \le O(d\log(T+d)).
\]
Since $z_s(\bar u)\ge T z_s(u)/(T+1)$, passing to the original comparator costs at most $T\log(1+1/T)\le1$.

Each group stores a constant number of matrices, vectors and scalars. The aggregate $Q$ takes one more polynomial. The gradient, metric and traces require $O(d^3)$ operations and at most this much space. In particular form the weighted sum before restriction, use one inverse pushed back through $A$, and evaluate each trace by an entrywise pairing in $O(d^2)$. The portfolio solve uses a positive definite matrix. The log step uses only scalar clipping. Computing the integer ceiling in §4 by successive doublings takes $O(\log(2d))$ operations. Each correction therefore costs $O(d^7\log(2d))$ operations. Multiplying by the worst-case loop bound of §6 proves the theorem. The potentially large and small reals in this argument are exact. The algorithm does not evaluate the log determinant, compute a minimizing pair, factor the $B_g$ into rows or sample a basis.

## 9. A faster version using only field operations

**Second theorem.** With the same regret, group and register bounds, the worst-case work per round can be reduced to $O(d^5\log^2(2d))$ real additions, subtractions, multiplications, divisions and comparisons. Here even the log scales and the exponentials are only devices in the proof. A stored determinant multiplier is a positive real. This still assumes exact arithmetic.

Only the correction changes. The linear constraints on its log coordinates will be approximated from the inside. The accuracy needed depends on the unknown starting gap. The key is a one-sided approximation whose error vanishes quadratically in the displacement from the starting scale.

### 9.1 A distance bound over the whole small sublevel set

Let $(v,t)$ have gap $g\le2^{-34}$ and write $X^*=(w,t^*)$. In the norm at the current point,
\[
 \|v-w\|_{M(v)}^2+\|t-t^*\|^2\le H^2 g.                                  \tag{10}
\]
We prove the stronger dependence on $H$ than in §4 to save a factor in running time. All assertions are trivial at zero gap. Otherwise Taylor's upper estimate in §4 along the negative portfolio gradient for distance $\sqrt{2g/K}$ gives $\|\nabla_v F\|_{M(v)^{-1}}\le\sqrt{2Kg}$. By (3) the portfolio displacement is at most $5\sqrt g$ in this norm. Hence $F(w,t)-\Psi\le32Kg$.

Hold $w$ fixed. Split $t-t^*$ into layers. On the positive coordinates sort decreasingly, take the gaps $\delta>0$ between successive values including a final zero and for each gap take the vector equal to $\delta$ on the top $j$ coordinates and zero elsewhere. Do the same with negative magnitudes and give those vectors a minus sign. All layers are nondecreasing functions of the same vector $t-t^*$. Any two layers have nonnegative mixed second derivative everywhere by the Laplacian formula, since their differences on each edge have the same weak sign, including when extended by zero on the barrier. Thus the increase from adding all layers dominates the sum of their individual increases from $t^*$. This follows by integrating the directional derivative of the next layer after adding its predecessors. All partial sums stay feasible.

For one layer on $j$ coordinates let $b=\sum_{i\text{ in layer}}(\tau-\ell_i^*)$. A positive layer has $b=0$ by optimality. If $b\ge j\nu/2$, the layer is negative and the first derivative alone pays at least $\mu j\nu\delta/2$. Otherwise the integer count argument in §3 gives initial cut at least $j\nu/4$. Along the first unit of change the cut stays at least $j\nu/324$ by the same eigenvalue comparison. Twice integrating up to distance one and continuing by convexity gives in both cases
\[
 F(w,t)-\Psi\ \ge\ (\mu\nu/648)\sum_{\rm layers}j\min(\delta^2,\delta).
\]
Write $B=648\cdot32Kg/(\mu\nu)$. There are at most $2m$ layers. Those with $\delta\le1$ sum to a vector of squared norm at most $2m B$ by Cauchy–Schwarz. The sum of the others has norm at most $\sum_{\delta>1}\sqrt j\,\delta\le B$. Thus $\|t-t^*\|^2\le4m B+2 B^2$. Since $B\le 2^{160}d g$, $m\le2^{64}d$ and $g\le1$, (10) follows.

### 9.2 A phase in coordinates relative to the current state

The incoming state $x_0$ has portfolio $v_0$ and stored multipliers $r_i=\exp(t_{0i})\in(0,1]$. Denote its gap by $g\le2^{-34}$. A phase uses the fixed metric $M(v_0)\oplus I$. Use portfolio points on the affine hyperplane, and offsets $q$ meaning $t=t_0+q$. We keep $x_0$ at offset zero. In the rest of this proof $\|\cdot\|$ is the phase norm, $F$ is expressed in these coordinates, $f=F-\Psi$, and gradients are vectors in this metric.

For each coordinate set an upper bound $b_i\le -t_{0i}$ as follows. If $r_i\le 2^{-H}$, take $H/4$. Otherwise double $r_i$ until $u=2^j r_i\in[1/2,1]$. For $-\log r_i=j\log 2-\log u$ approximate both nonnegative terms by the series for $-\log u$ (use $u=1/2$ for $\log 2$)
\[
 2\sum_{k=0}^{100h_0}\frac{\rho^{2k+1}}{2k+1},\qquad
 \rho=(1-u)/(1+u),\qquad h_0=\lceil\log_2 H\rceil.
\]
The geometric series integrated on $[0,\rho]$ gives this expansion with nonnegative remainder at most $3(1/3)^{200h_0+1}\rho^2$. Since $\rho\le(-\log u)/2$ and $j$ is an integer, in this branch
\[
 0\le -t_{0i}-b_i\le H^{-100}|t_{0i}|^2,\qquad b_i\ge |t_{0i}|/2 .
\]
Here $|t_{0i}|\le H$ in this branch. Let $C$ denote the affine portfolio hyperplane times the box $q_i\le b_i$. The portfolio need not be positive for a momentum vector in $C$.

Clip the optimal offsets from above at these bounds to obtain a comparison point $u_*$ with unchanged portfolio $w$. A coordinate in the first branch cannot be clipped by (10). In the second branch, if clipping occurs, $|t_{0i}|\le2H\sqrt g$ by (10). The displacement from the optimum is therefore at most $4\sqrt m\,H^{-98}g$. Since each log derivative has magnitude at most $\mu(D+\tau)$ everywhere,
\[
 f(u_*)\le H^{-80}g,\qquad \|x_0-u_*\|\le 2H\sqrt g.                    \tag{11}
\]
In particular small $g$ does not require a longer series.

To evaluate a multiplier at an offset $q_i$, use
\[
 \widehat r_i=r_i(1+q_i/P)^P,\qquad P=2^{200h_0}.
\]
For $|q_i|\le H^2\sqrt g$, this is positive and
\[
 0\le q_i-\log(\widehat r_i/r_i)\le q_i^2/P .
\]
This follows from the two elementary logarithm inequalities in §7 and $\log(1+x)\le x$. The multiplier stays at most one. For any such evaluation with portfolio within $1/2$ of $v_0$ in the phase metric, the error in the gradient vector and that in the function value are each at most $H^{-150}g$. Indeed the norm of the log perturbation is at most $\sqrt m H^{-196}g$. The log derivatives are bounded as in (11), and the joint Hessian in the fixed metric is bounded by $K(1+d)$ in this portfolio neighborhood for **all** log weights. For the latter bound use §3 with each trace at most $D$ and the barrier metric comparison. The function value itself need never be computed.

### 9.3 Projected acceleration

Let $L=2^{40}$, $s_0=LH$, $x=z=x_0$ and $s=s_0$. For $8s_0$ iterations first increase $s$ by $1/2$, then perform
\[
 y=(1-1/s)x+z/s,\qquad
 z'=\operatorname{proj}_{C}\big(z-(s/L)G(y)\big),\qquad
 x'=(1-1/s)x+z'/s
\]
and replace $x,z$ by $x',z'$. Here $G$ uses the approximate multipliers of §9.2 in the gradient formula. It is the metric gradient at the perturbed log point, with no differentiation of the power approximation. The projection just clips the offsets since the portfolio part is computed in the tangent basis.

We verify the steps, including the domains of the gradient evaluations. With $s$ equal to the index **after** any completed step (initially $s_0$), maintain
\[
 {\cal E}=s^2 f(x)+(L/2)\|z-u_*\|^2\le 2s_0^2 g .                    \tag{12}
\]
Initially it is at most $(1+2/L)s_0^2g$ by (11). Under this bound $f(x)\le2g$, $\|z-u_*\|\le2s_0\sqrt{g/L}$ and the same distance bound holds for $x$ by convex combinations from initialization. The portfolio of $x$ is within $20\sqrt g$ of $v_0$ by (3) applied to both. Thus the next $y$ is within $4\sqrt{g/L}$ of $x$, has positive portfolio and has offsets of norm at most $H^2\sqrt g$ by (11). In particular its gradient error is bounded as stated in §9.2.

In the box about $x$ of portfolio radius $1/2$ in the fixed metric and log radius $1/2$ in maximum norm, the exact Hessian is at most $4K$. Indeed the single-coordinate test of §4 gives group traces at most one at $x$ also for gap $\le2\cdot2^{-34}$, and the small relative portfolio changes and log changes give traces at most nine throughout the box. All portfolio points there are interior. The portfolio gradient at $x$ has norm at most $4\sqrt{K g}$ by Taylor's estimate for a move of length $\sqrt{g/K}$, taking the bound by continuity when $g=0$. At $y$ the computed portfolio gradient thus has norm at most $4\sqrt{K g}+16K\sqrt{g/L}+H^{-150}g$. Each computed log derivative has magnitude at most $11\mu$. Projection cannot increase any offset step from a feasible vector. Hence $x'-y=(z'-z)/s$ moves the portfolio by at most the displayed gradient bound divided by $L$, and each log by at most $11\mu/L$. The entire segment from $y$ to $x'$ stays in the box, so the smoothness estimate with constant $L$ applies. These same bounds, $s\le5LH$ and $m\le2^{64}d$ give the crude estimate $\|z'-u_*\|\le H^4$ before updating (12).

For clarity, smoothness at $y$, convexity toward $x,u_*$ and projection give
\[
 \begin{split}
 s^2 f(x')+(L/2)\|z'-u_*\|^2
 &\le s(s-1) f(x)+(L/2)\|z-u_*\|^2\\
 &\quad+s f(u_*)+s\|G(y)-\nabla F(y)\|\|z'-u_*\|.
 \end{split}
\]
Indeed the linear term after combining smoothness and convexity is $s\langle\nabla F(y),z'-u_*\rangle$. With $G(y)$ in its place it is at most $L(\|z-u_*\|^2-\|z'-u_*\|^2-\|z'-z\|^2)/2$ by the projection inequality. The last square cancels the smoothness cost. Since $s(s-1)\le(s-1/2)^2$, the total increase in the energy over any prefix is at most $40s_0^2(H^{-80}+H^{-146})g$. This closes the induction, including at $g=0$.

At the end $s=5s_0$, so $f(x)\le2g/25$. Return its portfolio and the power approximations to its multipliers. By (11) and (12) the offsets are within the required $H^2\sqrt g$ range. The resulting gap is less than $g/2$ for positive $g$ and zero at zero. Repeat $80 h_0$ phases, each from its current state, then perform the same trace-based rounding as §4 by setting the selected multipliers to one. This is at least the relative reduction needed in §5.

A phase has $O(d)$ iterations, each costing $O(d^3)$ operations with a fixed metric solve and a joint matrix assembly as in §8. Raising to $P$ uses $200h_0$ squarings per coordinate. Building the clipped box uses at most $H$ doublings per coordinate in the second branch plus $O(h_0)$ series terms. The worst-case loop bounds are uniform over all positive multipliers. Work per correction is $O(d^4\log(2d))$, giving the claimed total by §6. Only the current vectors, box, multipliers and matrix workspaces are needed in addition to the group summaries. Inserting a group, combining two at multiplier one, and executing both kinds of reset require only field operations and comparisons. This proves the second theorem.
