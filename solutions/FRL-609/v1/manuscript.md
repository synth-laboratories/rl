# How much can a domination number say about regret?

There are two quite different reasons that a cover can overstate the cost of learning. Some of its targets already reveal one another when they compete for probability. And a single paid action can sometimes check several of the remaining contenders, whichever contenders those turn out to be. Both effects matter even when **the covering linear program has an integral optimum**.

For every fixed integer value of the domination number and every admissible graph size, we give the sharp upper and lower extremes up to absolute factors. In particular we find the largest possible overestimate from using the fractional number alone, and exhibit both endpoints of the range between easiest and hardest graphs up to constant factors at the **same two** domination numbers. We first distinguish two meanings of “weak” and two different integrality gaps.

## 1. Experiment and statements

A graph has $K$ vertices. A play of $j$ incurs $\ell_t(j)$ and reveals $\ell_t(i)$ exactly for the out-neighbors $i\in A_j$. The loss incurred need not be observed. Against a known, fixed graph the value at integer horizon $T\ge1$ is
\[
 R(G,T)=\inf_\pi\sup_{\ell_{1:T}\in[0,1]^{K\times T}}
 \mathbb E_\pi\left[\sum_{t=1}^T \ell_t(I_t)-\min_i\sum_{t=1}^T\ell_t(i)\right].
\]
The learner uses only previous feedback and private randomness. Loss sequences are oblivious. Natural logs are used throughout. Every vertex has an observer and $U=\{i:i\notin A_i\}$ is nonempty. As in [Chen, Huang, Li and Zhang, §2.1](https://arxiv.org/pdf/2105.14260v2#page=5), let
\[
 m=\delta^\star=\min\left\{\sum_j y_j : y\ge0,\quad
                \sum_{j:i\in A_j}y_j\ge1\quad(i\in U)\right\},
 \qquad d=\delta=\text{the minimum with integral } y .
\]
Thus $1\le m\le d\le |U|\le K$. An independent set below is a subset of $U$ with **no** arc in either direction between any two of its members.

* The setup in the question includes strongly observable graphs. For a weakly observable graph in the sense of [Alon, Cesa-Bianchi, Dekel and Koren, PDF p. 5](https://proceedings.mlr.press/v40/Alon15.pdf#page=5), some $i\in U$ has $i\notin A_j$ for some $j\ne i$. We call this the weak case. It requires $K\ge3$. We cover **all** of $U$ in defining $d,m$ even in this case, as in the question. If that witness pair does not exist, each loopless vertex is observed from all others. For these strongly observable exceptions the large-horizon $T^{2/3}$ coefficient is zero by [Alon et al., Theorem 2](https://proceedings.mlr.press/v40/Alon15.pdf#page=7). For example, delete one loop from a complete graph. Here $d=m=1$.
* The gap $d/m$ is the gap for the minimum **cover**. [Chen et al., Theorem 3](https://arxiv.org/pdf/2105.14260v2#page=2) use the gap for the maximum **packing**. With $\nu$ the integral optimum of the LP dual in §4, that gap is $m/\nu$. The two LP values agree. Their integer optima can be very different. In particular, the displayed lower bound in the question using $d/m$ fails even in the weak case. This does not contradict Theorem 3 of that paper.

Here are convenient scales for $1\le x\le K$:
\[
 r(x)=\max\{j\in\mathbb N:j\ge1,\ j^j\le K/x\},\quad
 B(x)=\frac{x}{r(x)}+\log(ex),\quad W(x)=x\log(eK/x),\quad
 b(x)=\max\{1,x/\log(eK/x)\}.
\]
One can replace $r(x)$ up to constants by $1+\log(K/x)/\log(e+\log(K/x))$. Use
\[
 C_-(G)=\liminf_{T\to\infty} R(G,T)^3/T^2,\qquad
 C_+(G)=\limsup_{T\to\infty} R(G,T)^3/T^2 .
\]
No existence of a limiting constant is assumed. Comparisons $\lesssim,\gtrsim,\asymp$ have absolute constants. All extrema in the following display use weak graphs on $K\ge3$ vertices. Either $C_-$ or $C_+$ can be used for $C$.

**Theorem.** For each integer $1\le x\le K$,
\[
\begin{array}{c|cc}
 \text{constraint}&\min C(G)&\max C(G)\\ \hline
 m=d=x&\asymp B(x)&\asymp W(x)\\
 m=x&\asymp B(x)&\asymp W(x)\\
 d=x&\asymp B(b(x))&\asymp W(x)
\end{array}                                                     \tag{1}
\]
The maximum for **each** row, including at short horizons, satisfies
\[
 \max R(G,T)\asymp \min\{T,\sqrt{KT}+ W(x)^{1/3}T^{2/3}\}.          \tag{2}
\]
The same maxima hold in the larger class in the question. For every individual graph, including nonintegral $m$, the upper bound in (2) holds with $x=m$. So do the following lower bounds in the weak case:
\[
 R(G,T)\gtrsim
 \min\{T,B(m)^{1/3}T^{2/3}\}
 \gtrsim \min\{T,B(b(d))^{1/3}T^{2/3}\}.                          \tag{3}
\]
If one includes strongly observable exceptions in the minima, the minima are zero wherever such a graph realizes the constraint. The only possibilities for those exceptions are $d=m=1$ when there is a loop, and $d=2,\ m=K/(K-1)$ when there is none, by direct inspection.

For example take $x=h^2$ and $K=x h^h$ for integers $h\to\infty$. Even restricted to $d=m=x$, the smallest coefficient is of order $h$ and the largest of order $h^3\log h$. The proposed lower bound would make the smallest coefficient at least a constant times $h^2$. Conversely, stars with many leaves force a logarithm in the worst case. Neither number, nor the pair with $K$, determines regret to within a constant factor for each fixed graph.

The assertion is about extrema. It does not give an exact numerical leading constant, a sharp small-horizon **minimum**, or a constant-factor formula for every individual graph. In §§12–13 we narrow the coefficient gap for individual weak graphs to at most a double logarithm using a packing with a truncated entropy term. We also prove a separate lower bound for overlapping groups and show why the truncation can lose that full factor.

## 2. Paying for observations

Here is the learning bound used in both directions of the construction. At round $t$, write $p$ for the minimizer on the simplex of prior cumulative estimated loss plus a fixed separable regularizer $\sum_i F_i(p_i)$. Each $F_i$ is continuous at zero, smooth on $(0,1]$ with derivative tending to $-\infty$ at zero, and has positive, nonincreasing second derivative. The minimizer is interior by moving mass from a positive coordinate. Mix $p$ with exploration of weight $\gamma\le1/2$, chosen using the past and $p$. Put $q_i$ equal to the total probability of observing $i$, assumed positive, and estimate losses by observed loss divided by $q_i$, zero for unobserved coordinates. For a fixed path of losses this is conditionally unbiased. The exploration charge is at most $\gamma T$.

For completeness, denoting by $p'$ the next minimizer, the increment of the minimized objective is at least
\[
 \widehat\ell\cdot p'+\sum_i D_{F_i}(p'_i,p_i),\qquad
 D_F(z,x)=F(z)-F(x)-F'(x)(z-x)
\]
by first-order optimality. Subtracting this increment from $\widehat\ell\cdot p$, each coordinate with $p'_i\ge p_i$ contributes at most zero by nonnegative estimated losses. On the others $D_{F_i}\ge F_i''(p_i)(p_i-p_i')^2/2$. Completing the square, telescoping and evaluating the last minimum at the best fixed action gives
\[
 R_\pi(G,T)\le\gamma T+\operatorname{osc}\Big(\sum_iF_i\Big)
     +\frac12\sum_t\mathbb E\sum_i\frac1{q_i F_i''(p_i)}.            \tag{4}
\]
Here $\operatorname{osc}$ is the range on the simplex, and the second moment of each estimator is at most $1/q_i$. No independence between revealed coordinates is required.

On looped actions use $F_i(p)=-\sqrt{Tp}$. Since $q_i\ge p_i/2$ their total contribution to the range and variance terms is at most $5\sqrt{KT}$ by Cauchy–Schwarz. For loopless ones use $F_i=H_i/\eta$. A range bound $D$ for $\sum_{i\in U}H_i$ and a variance bound $\sum_{i\in U}1/(q_i H_i''(p_i))\le c_0/\gamma$ cost at most
\[
 D/\eta+c_0\eta T/(2\gamma).
\]
Thus if $D\ge1$ is a bound independent of $\gamma$ we take $\gamma=(D/T)^{1/3}$ and $\eta=\sqrt{D\gamma/T}$, using the trivial bound $T$ when $T<8D$. For fixed graphs and $T\to\infty$ we may also use the bounds $O(D)+o(1)$ and $(O(1)+o(1))/\gamma$, with universal constants in $O$ and graph-dependent convergence in $o$.

Define
\[
 f(x)=(1+x)\log(1+x)-x\log x,\quad f(0)=0 .
\]
For the universal upper bound take $H_i(p)=-f(mp)$. Its curvature is $1/[p(p+1/m)]$. By concavity and monotonicity of $f$, padding with zeros, the range is at most
\[
 K f(m/K)=K\log(1+m/K)+m\log(1+K/m)\le 2W(m).
\]
Spend half the exploration distribution on the fractional cover normalized by $m$. With the other half draw a target from $p$ and play any one of its observers. Then $q_i\ge\gamma(1/m+p_i)/2$ on $U$, so the variance sum is at most $2/\gamma$. This proves the desired upper bound, also with $m$ replaced by $d$ since $W$ is increasing. The regularizer is useful here because one part of the observation probability is uniform over targets and the other grows with the target probability.

## 3. Lower bounds by charging observation rounds

For any set $S\subseteq U$, write $v(S)$ for the fractional cost of covering just $S$ using the rows of the **whole** graph. For nonempty independent $S$ of size $n\ge2$ we have
\[
 R(G,T)\gtrsim\min\{T, (v(S)+\log n)^{1/3}T^{2/3}\}.              \tag{5}
\]
This is the testing argument behind [Chen et al., Theorem 2](https://arxiv.org/pdf/2105.14260v2#page=2), with dual weights instead of equal weights and the horizon cap included. In particular $v(S)\ge n/k$ if no row hits more than $k$ members. All random loss laws below are distributions over oblivious sequences. Comparing to a designated fixed action under each law lower bounds expected regret, and the worst deterministic sequence does at least as badly for that strategy.

Give actions outside $S$ loss one and candidates in $S$ independent fair Bernoulli losses across coordinates and rounds. Write $P_0$ for this null transcript law, $P_i$ for the law changing only candidate $i$ to mean $1/2-\Delta$, $0<\Delta\le1/4$. Let $H$ count outside plays, $N_i$ the times $i$ is observed, and $J$ the play at an independent uniform round. We include all plays and the independent index in the transcript. The null regret is at least $\mathbb E_0H/2$, and alternative regret at least both $\mathbb E_iH/2$ and $\Delta T(1-P_i(J=i))$. By the chain rule and the Bernoulli divergence bound,
\[
 {\rm KL}(P_0\Vert P_i)\le 8\Delta^2\mathbb E_0 N_i,\qquad
 {\rm KL}(P_i\Vert P_0)\le 8\Delta^2\mathbb E_i H.
\]
Indeed the learner uses the same kernels, new losses are independent, and $N_i\le H$.

Use an optimal dual packing $z$ on $S$, with sum $v=v(S)$ and $\sum_{i\in A_j}z_i\le1$ for all rows. Since $z_i\le1$ and $\sum z_i N_i\le H$, Pinsker's inequality and Cauchy–Schwarz give
\[
 \sum_{i\in S}\frac{z_i}{v}P_i(J=i)
 \le \frac1v+2\Delta\sqrt{\mathbb E_0H/v}.
\]
For $v\ge2$ take $\Delta=c\min\{1,(v/T)^{1/3}\}$ with a sufficiently small absolute $c$. If $\mathbb E_0 H<\Delta T$ the right side is at most $3/4$. Otherwise the null suffices. For $n\ge4$ give the alternatives equal prior. The mutual information is at most the average divergence to $P_0$, by subtracting the nonnegative divergence of the mixture. If each $\mathbb E_iH<\Delta T$, take $\Delta=c\min\{1,(\log n/T)^{1/3}\}$. Fano's inequality bounds average success by $(8\Delta^3 T+\log 2)/\log n\le3/4$. If one of these expectations is larger its regret suffices. Equality in either threshold can go to the costly case.

For bounded terms, every weak graph has a witness $i,j$ from §1. Give $j$ constant loss $1/2$, $i$ fresh Bernoulli loss of mean $1/2\pm\Delta$ and all others loss one. Only outside plays can reveal $i$. If $\mathbb E_-H\ge\Delta T$ this costs at least $\Delta T/2$, taking $H$ now outside $\{i,j\}$. Otherwise the divergence from minus to plus is at most $32\Delta^3T$, so with $\Delta=cT^{-1/3}$ the two probabilities of $J=i$ differ by at most $1/2$. Either $P_+(J=i)$ or $P_-(J\ne i)$ is at least $1/4$. This gives $\gtrsim T^{2/3}$ and completes (5) since an independent pair supplies a witness.

## 4. Round the packing with a variable row capacity

By LP duality,
\[
 m=\max\left\{\sum_{i\in U}z_i:z\ge0,\quad
                    \sum_{i\in A_j\cap U}z_i\le1\quad(j\in V)\right\}.      \tag{6}
\]
Fix an optimizer. Draw each $i$ independently with probability $z_i/4$. Delete a selected tail if it has any selected out-neighbor. Since tails in $U$ lack loops, the expected number so deleted is at most $m/16$ by independence, the union bound and (6). In addition, in every row containing more than $h=4r(m)+4$ initially selected targets, delete them all. For a row count $X$, its mean is at most $1/4$, and
\[
 \mathbb E X\mathbf1_{\{X>h\}}
 \le (h+1)\mathbb E\binom X{h+1}\le \frac{(1/4)^{h+1}}{h!}.
\]
The last step follows by expanding the power of the mean and keeping distinct indices. With $a=r(m)+1$ we have $K/m<a^a$ and $(4a)!\ge a^a$. Thus the second deletion costs at most $m/16$ in expectation, even summed over all $K$ rows. Some outcome leaves an independent set of at least $m/8$ vertices with no row hitting more than $h$. When $m\ge16$ apply (5), and for smaller $m$ use the witness pair argument. This proves the first inequality in (3).

Here is the separate conversion to integer domination. Draw $\lceil m\log(|U|/m)\rceil$ rows independently from the normalized fractional cover. The expected number of uncovered targets is at most $m$ by the exponential bound on a miss. Add one observer for each uncovered target. Thus $d\le W(m)+1\le2W(m)$. With $L=\log(eK/d)$, monotonicity and
\[
 2 W(d/(16L))=\frac d{8L}\left(L+\log(16L)\right)<d
\]
(using the same formula for positive arguments below one) imply $m\ge b(d)/16$. The function $B$ is nondecreasing and changing its argument by a bounded factor within $[1,K]$ changes it by at most a bounded factor. To see this for $r$, put $z=\log(K/x)$. For large $z$ the solution of $u\log u=z$ lies between $z/\log z$ and $2z/\log z$ by substitution. For bounded $z$ use $r\ge1$. This proves the equivalent expression in §1 and the second inequality in (3).

## 5. Hardest graphs and the finite-horizon maximum

The large-horizon lower bound for the disjoint stars below is already a consequence of [Chen, He and Zhang, Theorem 1.7](https://proceedings.mlr.press/v235/chen24p.html). We include a direct proof to handle arbitrary integer horizons with one set of constants.

If $K<512x$, take a directed cycle of length $x\ge2$ without loops and make the remaining vertices isolated looped actions. Each cycle target has its own unique observer, so $d=m=x$. For $x=2$ there is a spare loop. For $x\ge3$ the cycle itself witnesses weakness. Alternating vertices, skipping the last on an odd cycle, give an independent set of size $\lfloor x/2\rfloor$ with at most one member in each row. Use (5) or the witness pair bound. For $x=1$ take a single loopless target, one looped observer and at least one more isolated loop. In this range $W(x)\asymp K$, and the capped $K^{1/3}T^{2/3}$ term already dominates the capped square-root term.

If $K\ge512x$, use $x$ groups of $s=\lfloor K/(2x)\rfloor\ge256$ targets each. No target has any outgoing arcs. Each group has its own looped probe revealing that entire group. All unused vertices are isolated looped actions, at least $K/4$ in number. Again $m=d=x$, and the graph is weak. The isolated actions alone require $\gtrsim\min(T,\sqrt{KT})$ regret. Indeed, make all others cost one and use the null and one-improved alternatives from §3 on these $a\ge K/4$ actions. This time $\sum_iN_i\le T$, so uniform average success is at most $1/a+2\Delta\sqrt{T/a}$. Take $\Delta=c\min(1,\sqrt{a/T})$.

For the weak term, put fair independent coins on all targets and loss one elsewhere. Under alternative $(g,i)$ improve only the $i$th target in group $g$ by
\[
 \Delta=c\min\{1,(x\log s/T)^{1/3}\}.
\]
Let $H_g$ count probes of $g$ and put $u=\lfloor(\log s)/(32\Delta^2)\rfloor$. Generate independent streams for all targets in observation order, extending them with unused coins as needed. This gives exactly the transcript law since decisions precede each fresh vector. Under the null let $Y_{gi}$ be the likelihood ratio of the first $u$ coins of target $(g,i)$ for the improvement. These independent random variables have mean one and second moment $(1+4\Delta^2)^u\le s^{1/8}$. The modified law with density $Y_{gi}$ agrees with the alternative through the decision to request probe $u+1$, including when that decision is never made. Thus, with $J$ as in §3,
\[
 P_{gi}(J=(g,i))
 \le\mathbb E_0[Y_{gi}\mathbf1_{\{J=(g,i)\}}]
    +\mathbb E_0[Y_{gi}\mathbf1_{\{H_g>u\}}].
\]
For fixed $g$, the average of the first term over $i$ is at most $s^{-7/16}$ by Cauchy–Schwarz and disjointness. The second average is at most $P_0(H_g>u)+s^{-7/16}$ since the variance of the average likelihood is at most $s^{-7/8}$. If $\mathbb E_0\sum_gH_g\ge\Delta T$, null regret suffices. Otherwise averaging over $g$ gives success at most
\[
 2s^{-7/16}+\frac{\Delta T}{x(u+1)}
 \le 2s^{-7/16}+32c^3<1/2
\]
for small absolute $c$. Hence the required term follows from $\log s\asymp\log(eK/x)$. Taking the worse of the two loss constructions on the same graph proves (2), and taking $T\to\infty$ proves the last column of (1).

## 6. Only pay for the contenders that cannot see one another

Here is a useful bound for any specified graph. Put $\alpha=\max |S|$ over independent sets and $v=\max v(S)$ over the same sets. Then
\[
 v+\log(e\alpha)\ \lesssim\ C_-(G)\le C_+(G)
   \ \lesssim\ v\log(e\alpha/v)                                   \tag{7}
\]
in the weak case. The lower bound follows by using (5) separately for each maximum and the witness pair for constants. For the upper bound, fix $\gamma$ tending to zero as in §2, put $\tau=\sqrt\gamma$ and $\lambda=\sqrt\tau$. In each round call a loopless vertex large if $p_i>\tau$. Let $S$ consist of the large ones with no incoming arc from another large loopless vertex. This is independent, even for a directed graph. Spend half the exploration on a uniform random action, giving $q_i\ge\gamma/(2K)$ everywhere. On $S$ spend the other half on a mixture of two rules in equal proportions. One uses a normalized optimal fractional cover of $S$, giving $q_i\ge\gamma/(4v)$, and the other uses the target rule of §2. When $S$ is empty this part can be arbitrary.

With $w=p+1/\alpha$ take the following $H_i$ for each $i\in U$:
\[
 H_i(p)=-f(vw)+\lambda p\log p .
\]
The first term has slope in absolute value at most $v\log(1+\alpha/v)$, so its summed range is at most that much since it is decreasing and $\sum p_i\le1$. The summed entropy term has range $O(\lambda\log(eK))$. The inverse curvature is at most both $w(w+1/v)$ and $p/\lambda$. On $S$ $q_i\gtrsim\gamma(1/v+p_i)$, and $1/\alpha\le1/v$ and $\sum_S w_i\le2$ give variance cost $O(1/\gamma)$. On small vertices use inverse curvature at most $\tau/\lambda$ and the uniform exploration. On large ones outside $S$ use bounded inverse curvature and $q_i\ge\tau/2$ from a large observer. After multiplication by $\gamma$ these last two sums are $o(1)$ uniformly over $p$ at fixed $K$. Apply (4). This proves (7).

### A stronger bound for observations across groups

Suppose $U$ consists of $g$ groups. Inside each group at least one arc joins every pair, in either direction. Let the groups be partitioned into $a$ blocks. Assume in each block every choice of up to $s$ targets from distinct groups is contained in some row. We take $1\le s\le g$ and $1\le a\le g$. A sufficient bound is
\[
 C_+(G)\lesssim D=\frac gs+a\log(eg/a).                            \tag{8}
\]
In particular with $a=\lceil g/s^2\rceil$ this is $O(g/s+\log(eg))$. Indeed if $g\ge s^2$, $a\le 2g/s^2$ and $\log(eg/a)\le1+2\log s$. Otherwise $a=1$.

Use the same threshold, uniform half and small entropy term. The set $S$ contains at most one target from each group. Put $w_i=p_i+1/g$ and use
\[
 H_i(p_i)=-\frac{4\sqrt g}{s}\sqrt{w_i}-f(a w_i)+\lambda p_i\log p_i.
\]
The two decreasing terms have maximum absolute slopes $2g/s$ and $a\log(1+g/a)$, so the required range bound follows. Their curvatures and that of the entropy term give
\[
 \frac1{H_i''(p_i)}\le
 \min\left\{\frac{s}{\sqrt g}w_i^{3/2},\ w_i(w_i+1/a),\ p_i/\lambda\right\}.    \tag{9}
\]
The vertices outside $S$ are handled exactly as in (7).

For block $B$ let $S_B$ be its members in $S$, $u_B=\sum_{i\in S_B}\sqrt{w_i}$, $u=\sum_Bu_B$. If $u=0$ there is nothing to arrange. Otherwise $u\le\sqrt{2g}$ since $|S|\le g$ and $\sum_S w_i\le2$. For the second half of exploration draw a block with probabilities
\[
 t_B\ge\frac13\left(\frac1a+\sum_{i\in S_B}p_i+\frac{u_B}u\right).
\]
These lower bounds sum to at most one. In a nonempty block draw at most $s$ of $S_B$ with marginals
\[
 \rho_i=\min(1,s\sqrt{w_i}/u_B).
\]
Indeed these coordinates lie in $[0,1]$ with sum at most the integer $s$. The polytope has integral vertices since two fractional coordinates can be perturbed oppositely and a single fractional coordinate has slack in the sum constraint. Play a row containing the draw. Empty choices allow any play. Thus $q_i\ge\gamma t_B\rho_i/2$. When $\rho_i<1$ this is at least $\gamma s\sqrt{w_i}/(6\sqrt{2g})$, and the first term in (9) bounds the variance summand by $6\sqrt2\,w_i/\gamma$. Otherwise $q_i\ge\gamma(1/a+p_i)/6$ and the second term bounds it by $12w_i/\gamma$ since $1/g\le1/a$. Summing proves (8). The shift $1/g$ is what permits this range bound even with extremely many targets in each group.

## 7. An easy graph with both numbers prescribed

Let $x$ be an integer. If $r(x)<16$, $W(x)\lesssim B(x)$ with an absolute constant and §5 suffices. For $x=1$ in the remaining range use the single-target graph of §5 and (7). Otherwise put
\[
 g=x,\qquad s=\min\{g,\lfloor r(x)/8\rfloor\}\ge2,\qquad
 a=\lceil g/s^2\rceil .
\]
Partition the $g$ groups into $a$ blocks of sizes between $s$ and $s^2$. This is possible by balancing. Indeed if $a\ge2$ then $g>(a-1)s^2\ge as$. Give each group $s$ loopless targets with all directed arcs between distinct targets in the group and none from the targets to other groups. In each block, for **every** choice of $s$ distinct groups and one target in each, add a separate looped probe seeing exactly that choice besides itself. This covers every smaller choice by extension. The number of vertices used is at most
\[
 gs+a(s^2)^s s^s\le g(s+s^{3s})\le g\,r(x)^{r(x)}\le K .
\]
Pad to $K$ with isolated looped actions. Each target has an observer and some other vertex misses it. The graph satisfies (8), so $C_+\lesssim x/s+\log(ex)\lesssim B(x)$.

Every row sees at most $s$ of the $gs$ targets. The dual weights $1/s$ therefore give $m\ge g$. To cover integrally with $g$ probes, order the groups cyclically in each block, number the members of each group $0,\ldots,s-1$, and start one window at each group. In a window of $s$ consecutive groups take target $j$ at offset $j$. Each target occurs in exactly one window, proving $d=m=g$. For $s\ge3$ the integral packing can take at most one target per block. A pair from distinct groups is seen by a probe and a pair in one group is seen by a third member. Conversely one per block works. Thus $\nu=a$ while $d/m=1$. This proves the first two minimum claims and gives the counterexample from §1.

### 7.1 A finite counterexample family with a specified learner

We give a variant for which the whole separation from the proposed lower bound can be checked using only finite sums and elementary real inequalities. It also makes explicit how late the horizon may need to be in a graph chosen for its small leading coefficient.

Fix an integer $s\ge2$. Take $s^2$ groups indexed by pairs $(a,b)$ from $\{0,\ldots,s-1\}^2$, with targets $(a,b,c)$ for $0\le c<s$. As above each target observes the other members of its group and nothing else. Give **every ordered list** of length $s$ of targets a looped probe observing precisely its entries and itself. Repetition is permitted, so this graph also has rows for tuples from a single group. Put
\[
 K=s^3+(s^3)^s .
\]
Constant lists observe every target and also supply witnesses of weakness. The uniform packing on targets with weight $1/s$ is feasible. For each pair $(a,c)$ use the probe $j\mapsto(a,j,c)$. These $s^2$ probes cover all targets, so $d=m=s^2$. At most one target can belong to any integral packing since every pair is jointly observed. In particular the integral packing optimum is one.

For this graph, at every $T\ge sK^9$ there is a policy with
\[
 R_\pi(G,T)\le 99\,s^{1/3}T^{2/3}.                                \tag{10}
\]
Use $\gamma=(s/T)^{1/3}\le 1/K^3$, $\eta=\gamma^2$ and $\tau=1/K^2$. The following regularizer works on **all** coordinates:
\[
 H(p)=-\sqrt{p+s^{-2}}-\frac1K\sqrt{p+\tau}.
\]
Its summed range is at most $s+1$, by subtracting the value at zero and rationalizing the two differences. Choose a simplex minimizer of
\[
 \Phi(L)=\min_p\sum_i \left(\eta L_i p_i+H(p_i)\right)
\]
for $L$ the cumulative estimates. A minimizer exists by compactness and can have zero coordinates. For a nonnegative increment $z$, write $p'$ for the new minimizer. Then
\[
 \eta \langle p,z\rangle
 \le\Phi(L+z)-\Phi(L)+4\eta^2\sum_i z_i^2 W_i,\qquad
 W_i=\min\{(p_i+s^{-2})^{3/2},K(p_i+\tau)^{3/2}\}.
\]
Indeed evaluating the old objective at the midpoint shows that its increase from $p$ to $p'$ is at least the sum of $H(p_i)+H(p_i')-2H((p_i+p_i')/2)$. For $u\ge v>0$,
\[
 2\sqrt{(u+v)/2}-\sqrt u-\sqrt v
 =\frac{(\sqrt u-\sqrt v)^2}{2\sqrt{(u+v)/2}+\sqrt u+\sqrt v}
 \ge\frac{(u-v)^2}{16u^{3/2}} .
\]
The gap is nonnegative in either order. For decreasing coordinates use either square root to get a penalty at least $(p_i-p_i')^2/(16W_i)$ and complete the square. Increasing coordinates incur no stability cost.

With probability $1-\gamma$ play from $p$. With $\gamma/2$ play uniformly over all actions. In the remaining $\gamma/2$ choose a probe as follows. Let $S$ contain actions with $p_i>\tau$ and no observer $j$ with $p_j>\tau$. It contains only targets, at most one in each group. Write $w_i=p_i+s^{-2}$. Since $\sum_S w_i\le2$, Cauchy–Schwarz gives $\sum_S\sqrt{w_i}\le2s$. Use $s$ independent draws with replacement from a distribution on targets assigning each $i\in S$ at least $\sqrt{w_i}/(2s)$, putting surplus anywhere. The chance of seeing $i\in S$ on this branch is at least $\sqrt{w_i}/4$, since $1-(1-x)^s\ge sx/(1+sx)$ and $\sqrt{w_i}\le2$.

For $i\in S$ this gives $W_i/q_i\le 8w_i/\gamma$. If $p_i\le\tau$, then $W_i\le4/K^2$ and $q_i\ge\gamma/(2K)$. In the remaining case $W_i\le4$ and $q_i\ge\tau/2$. Thus off $S$ each contribution is at most $8/(K\gamma)$, giving $\sum_i W_i/q_i\le24/\gamma$. Using exactly the importance estimates of §2, the expected regret against each fixed action is bounded by
\[
 \gamma T+(s+1)/\eta+96\eta T/\gamma\le99\,\gamma T.
\]
This holds for every loss list. In particular $R(G,T)^3/(m T^2)\le 99^3/s$. Taking $s$ large then **any** sufficiently large horizon rules out a positive universal lower constant with the cover gap.

## 8. An easy graph at prescribed integer cost alone

The previous graph cannot exploit a large gap between the two covers. We now arrange that covering **all** targets integrally is expensive but covering any current set of contenders remains cheap.

Write $L=\log(eK/x)$. If $L$ is bounded by a sufficiently large absolute constant, the construction in §5 suffices since $B(b(x))\gtrsim x$ in this range, with a constant depending just on that threshold. Otherwise let
\[
 g=\lceil 128 x/L\rceil+2,\qquad M=\lfloor K/(2g)\rfloor,\qquad
 s=\min\left\{g,\left\lfloor\frac{\log M}{32\log\log M}\right\rfloor\right\},
 \qquad a=\lceil g/s^2\rceil .
\]
Uniformly, $g\asymp b(x)$ and $\log M\asymp L$, since $x/g$ is between $1/131$ and $L/128$. In particular $\log M\ge L/2$ for all sufficiently large $L$, $s\ge2$ and $s\asymp\min(g,r(b(x)))$. Use blocks of sizes $s$ to $s^2$ as before, but with $M$ targets per group. Within each group orient every pair independently and uniformly in one direction. No targets see themselves or any other vertices outside their group.

For each subset of $s$ groups in one block, create $\lfloor M^{1/3}\rfloor$ new looped probes. For each, include every target in those groups independently with probability $1/s$, and no others. All the choices across probes and the internal orientations are mutually independent. Call a probe assigned to each of those $s$ groups, even if it happens to miss all members of one. There are at most $s^{2s}M^{1/3}\le M^{1/16+1/3}$ probes per block for large $M$. The $gM$ targets and all the probes fit within $K$ with room for at least two extra isolated looped actions.

The following two properties hold simultaneously for some realization of **each** block.

1. Every choice of one target from each of any $s$ groups in the block has a common probe. Failure has probability at most
\[
 s^{2s} M^s\exp(-\lfloor M^{1/3}\rfloor s^{-s})=o(1)
\]
by the union bound and $s^s\le M^{1/32}$.
2. In any cover, for each group the number $h$ of internal actions taken and number $j$ of selected probes assigned to that group satisfy
\[
 h+j/s\ \ge\ (\log M)/8 .
\]
Indeed for fixed choices violating this bound, a target outside the $h$ is missed with probability $2^{-h}(1-1/s)^j\ge M^{-3/8}$, since $\log(1-1/s)\ge-2/s$. These misses are independent across the other targets. Complete coverage thus has probability at most $\exp(-(M-h)M^{-3/8})$. Across the at most $s^2$ groups and all choices of these actions there are at most $\exp(O(s(\log M)^2))$ cases, which still gives failure probability $o(1)$. No other actions see the group.

The estimates are uniform in the block size. Choose a successful realization separately in each block. No union bound over the potentially much larger number $g$ of groups is required. Summing property 2 charges each selected probe exactly once, so $d\ge g\log M/8\ge x$. Property 1 and (8) imply $C_+\lesssim g/s+\log(eg)\lesssim B(b(x))$.

Finally increase the coverage of a spare looped action by adding arcs to targets one at a time until $d=x$. With all such arcs present $d=1$. Each arc lowers $d$ by at most one since a new cover can be completed in the preceding graph by adding one old observer for the newly hit target. A second spare misses every target throughout, ensuring weakness. All upper bounds still apply, since the learner can ignore extra observations. This proves the last minimum claim of (1).

## 9. Context

A qualitative separation at $m=d=1$ already follows by combining earlier results. Fix $K\ge3$. Give one vertex a loop and let it observe every other vertex. If one leaf has no outgoing edges and all other leaves observe only themselves, [He and Zhang, Theorem 2](https://arxiv.org/pdf/2205.15076v2#page=3) give a constant upper bound on the cubed long-run coefficient. If all $K-1$ leaves instead have no outgoing edges, they form a packing-independent set of size $K-1$ and row capacity $K-1$. The logarithmic term in [Chen et al., Theorem 2](https://arxiv.org/pdf/2105.14260v2#page=2) gives a lower bound of order $\log K$ on that scale. Both graphs are weakly observable. This comparison does not make the ratio to $m$ vanish. In §7.1, $m=d$ grows and the ratio of the cubed coefficient to $m$ tends to zero.

The [fractional domination upper bound of Chen et al.](https://arxiv.org/pdf/2105.14260v2#page=2) has a $\log K$ factor inside the cube root and a horizon condition. Their packing test and LP rounding motivate (5) and (6). Here we increase the permissible number of hits per row just enough to control **all** the rows after rounding, and give constructions showing how far this can go. [He and Zhang](https://arxiv.org/pdf/2205.15076v2#page=2) decompose learning over a partition of the graph. [Chen, He and Zhang](https://proceedings.mlr.press/v235/chen24p.html) give the additive lower bound for separated parts used for perspective in §5. By contrast the probes in §§7–8 can serve many different choices of groups, with the chosen members depending on the current probabilities. [Lee and Yoo](https://arxiv.org/pdf/2611.04307v1#page=1) study efficient perturbed-leader methods and best-of-both-worlds guarantees. We optimize the dependence on the graph in an adversarial problem without a computational budget. The curvature in §2 also appears in the [related analysis of paid observations on looped undirected graphs](../../FRL-608/v1/manuscript.md), where the self-observation terms and horizon scaling are different.

The lower and upper extremes above quantify precisely what is lost by retaining only either domination number. In particular, the maximum of the fractional cost of covering an independent set and the logarithm of the independence number gives a useful test, but (7) alone can leave a logarithmic gap. The stars and the blocks illustrate why one must keep track of which combinations can be checked simultaneously.

## 10. Explicit finite bounds on every weak graph

Here are quantitative versions of the individual upper and lower bounds. They admit a direct proof using only finite experiments, including the change of law. Write $M(D)=\min\{T,(DT^2)^{1/3}\}$ and $D_a(u)=u/a+1+\log u$. For every weak graph and every integer $T\ge1$,
\[
 \frac{M(D_a(m))}{256}\le R(G,T)\le
 \min\{T,66(W(m)T^2)^{1/3}+34\sqrt{KT}\},
 \qquad a\in\mathbb N,\ a\ge2,\ K\le m a^a .                     \tag{11}
\]
In particular $a=r(m)+1$ works. There is an integer-cost version with the same constants. On the right replace $m$ by $d$. On the left **and in the admissibility test for $a$**, replace $m$ by
\[
 b_2(d)=\max\{1,d/(2\log(eK/d))\}.
\]

### A projection proof of the LP step and a rounding bound without a ceiling

For clarity, weak duality follows by multiplying the covering constraints by the packing weights and summing in both orders. Each packing coordinate is at most one since that target has an observer, so compactness gives a maximum $m'$ in (6). It is at least one by a single target. Extend all packings by zero on looped vertices. For an action law $p$ put $q_i(p)=\sum_{j:i\in A_j}p_j$. Minimize over the simplex the sum of the squares of $w_i=(1/m'-q_i(p))_+$ for $i\in U$, taking $w_i=0$ elsewhere. At a minimum every pure row $j$ satisfies
\[
 \sum_{i\in A_j} w_i\le c=\sum_i w_i q_i(p).
\]
Indeed mix $p$ with row $j$ with weight $\epsilon$. The change is at most twice $\epsilon$ times the right minus left difference, plus $\epsilon^2\sum_{i\in U}(q_i(p)-\mathbf1_{\{i\in A_j\}})^2$, by $(x+y)_+^2\le x_+^2+2x_+y+y^2$. A negative first-order coefficient is impossible. If any $w_i>0$, then $m'c<\sum_i w_i$. Dividing $w$ by the midpoint between $c$ and $\sum_i w_i/m'$ gives a feasible packing with mass above $m'$. Consequently $m'p$ covers and $m'=m$.

For an optimal cover $y$, include each $j$ independently with probability $1-\exp(-t y_j)$ for $t\ge0$. The expected number included is at most $tm$. The miss probability of $i\in U$ is $\exp(-t\sum_{j:i\in A_j}y_j)\le e^{-t}$. Repair each miss with one observer, counting distinct rows only. With $t=\log(|U|/m)$, nonnegative by (6), this proves
\[
 d\le m\log(e|U|/m)\le W(m).
\]
Thus $d/m\le\log(eK/d)+\log(d/m)$. Since $\log u\le u/2$ for $u>0$ by the tangent at two, $b_2(d)\le m$. Now $W$ is nondecreasing on $[1,K]$ and $D_a$ is increasing, which gives the integer version of (11).

### Upper bound with one regularizer for all the actions

Use any fractional cover of mass $m\in(0,K]$ and set $\gamma=(W(m)/T)^{1/3}$. If $\gamma>1/2$ any policy suffices. Otherwise set $\eta=\gamma^2$, $w=\eta\sqrt T$, $c=1/K$, $b=1/m$, $t=\gamma/K$. Use the midpoint update of §7.1 with
\[
 C_b(x)=x\log x-(x+b)\log(x+b),\qquad
 H(p)=C_b(p+c)/b-w\sqrt{p+t}.
\]
The summed range is at most $W(m)+2w\sqrt K$. Indeed $C_b$ decreases with maximum absolute slope on $[c,\infty)$ equal to $\log(1+b/c)$, and $\log(1+K/m)\le1+\log(K/m)$. The sum of the shifted roots is at most $\sqrt{K(1+\gamma)}$.

The one-step estimate there holds with weights
\[
 W_i=\min\{(p_i+c)(p_i+c+b), (p_i+t)^{3/2}/w\}.
\]
For the logarithmic term, $C_b''(x)=b/[x(x+b)]$ is decreasing, so the midpoint gap at $x\ge y>0$ is at least $b(x-y)^2/[16x(x+b)]$. One can also verify the required constant without differentiation. Put $D(u,v)=u\log(u/v)-u+v\ge(\sqrt u-\sqrt v)^2$ by $\log z\le z-1$ at $z=\sqrt{v/u}$. The tangent remainder from $y$ to $x$ is $D(x,ry)+D(b,rb)$ for $r=(x+b)/(y+b)$. If $x\ge y$, then $x-ry=rb-b=b(x-y)/(y+b)$ and $r\ge1$. Bounding each squared difference of roots below by the squared difference divided by four times the larger argument gives at least
\[
 \frac{b^2(x-y)^2}{4(y+b)^2}\left(\frac1x+\frac1{rb}\right)
 \ \ge\ \frac{b(x-y)^2}{4x(x+b)} .
\]
Take the base point to be the midpoint and add the nonnegative remainder to the smaller endpoint. The root term is treated as in §7.1.

Play from $p$ with weight $1-\gamma$, uniformly with weight $\gamma/2$, from the normalized cover with weight $\gamma/4$, and with the remaining weight $\gamma/4$ draw $i$ from $p$ and play one designated observer of $i$. The observation probabilities $q_i$ are positive. On loopless vertices $q_i\ge\gamma(p_i+b)/4$, so $W_i/q_i\le8(p_i+c)/\gamma$ as $c\le b$. On looped vertices $q_i\ge(p_i+t)/4$, giving $W_i/q_i\le4\sqrt{p_i+t}/w$. Thus the total is at most $16/\gamma+8\sqrt K/w$. The midpoint inequality, conditional unbiasedness and telescoping bound regret by
\[
 \gamma T+\frac{W(m)+2w\sqrt K}{\eta}
     +4\eta T(16/\gamma+8\sqrt K/w).
\]
Substitution gives the upper bound in (11). The same argument works in the strongly observable exceptions with $U\ne\varnothing$.


### A finite observation-count inequality

Let two i.i.d. experiments $P,Q$ be given. A play selects $j$ before the draw. For each $j$ suppose there is a positive random variable $r$ of that draw with
\[
 \mathbb E_P\log r\le \kappa g(j),\qquad
 \mathbb E_P[f(Y_j)/r]=\mathbb E_Q f(Y_j)
\]
for every function of the feedback $Y_j$, where $\kappa,g$ are nonnegative. The experiments below have finite support. For any set of actions let $N_P,N_Q$ be its expected play counts, and let $H_P$ be the expected sum of $g$ over the plays under $P$. Then for every $x\ge0$,
\[
 \log(1+x)N_P \le x N_Q+T\kappa H_P.                              \tag{12}
\]
To prove this fact from finite sums, replace the right side by
\[
 T F(t)+(x/t) N_Q+T\kappa H_P,\qquad F(t)=\log t-1+1/t
\]
and prove it for every $t>0$ by induction, starting at zero plays. For the current play indicator $I$ use $\log(1+x)I\le F(t)+(x/t) I$, by $\log z\le z-1$ with $z=(1+xI)/t$. For the remaining $T-1$ plays use the induction hypothesis with parameter $tr$. The expected fee under $P$ is at most $F(t)+\kappa g(j)$ per remaining play, since $\mathbb E_P(1/r)=1$. The term involving future $Q$ counts averages under $Q$ after removing $1/r$ because it depends on the draw only through feedback. Average also over the current play, whose conditional law is the same given the same history. Nonnegativity allows $T$ in both cost coefficients. This proves the strengthened claim from each history. Take $t=1$.

The conditional decision rule at a fixed history can always be taken to depend on that history alone. On a finite tree, condition the original private seed on producing the past plays along the specified sequence of displays. The probability of the displays given those actions contributes a factor independent of the seed. Use any rule on null histories. This reproduces play probabilities under either law by multiplication, also on each fixed loss sequence. On these finite tests one real coordinate suffices to label all histories including the initial label zero.

### Lower bound, including short horizons

Let $R$ bound expected regret against every comparator on every legal fixed sequence. In particular $R\ge0$. The same cap applies under any independent draw of an oblivious loss list. On a subset $S$, put independent fair signs $Z_i$ with losses $(1+Z_i)/2$ and loss one elsewhere. Tilt at a single $i\in S$ by density $1+2u Z_i$ per round, with $u=0,\pm\delta$ and $0<\delta\le1/4$. The mean loss at $i$ becomes $1/2+u$. Compare any two tilts at $i$. When $i$ is hidden use $r=1$ because averaging over its sign gives the same display law under both tilts. Otherwise take the ratio $f/f'$ of the first density to the second. Since
\[
 f\log(f/f')\le f-f'+(f-f')^2/f',\qquad f'\ge1/2,\qquad |f-f'|\le4\delta ,
\]
(12) applies with $\kappa=32\delta^2$ and $g(j)=\mathbf1_{\{i\in A_j\}}$.

Write $P_i^-,P_i^+,P_0$ for the improved, worsened and fair laws, $N_i$ for expected plays of $i$, $H_i$ for expected observations of $i$, and $O$ for expected plays outside $S$, all subscripted or evaluated at the applicable law. By comparing to $i$,
\[
 O(P_i^-), O(P_0)\le 2R,\qquad
 \delta(T-N_i(P_i^-))\le R.
\]
If $|S|\ge2$, comparing to another member gives $\delta N_i(P_i^+)\le R$. Set $X=64\delta^3T$.

* If $X\le1$, use $S=\{i,j\}$ for a weak witness $i\notin A_i\cup A_j$ with $i\ne j$. Comparing $P_i^-$ to $P_i^+$ at $x=1$ for plays of $i$ gives $(\delta T-R)/2\le R+XR$ since $\log2\ge1/2$ and $H_i(P_i^-)\le 2R$. Hence $\delta T\le5R$.
* Let $S$ be independent with $n\ge2$ members and at most $h$ hits per row. Compare $P_0$ to $P_i^-$ at $x=1$ for **nonplays** of $i$. Summing gives $\delta(n-1)T/2\le nR+XhR$, since $\sum_i H_i(P_0)\le2hR$. If $Xh\le n$, then $\delta T\le8R$.
* On the same set compare $P_i^-$ to $P_0$ at $x=n$ for plays of $i$. Averaging gives $L(\delta T-R)\le \delta T+XR$, with $L=\log(1+n)$, since $H_i(P_i^-)\le2R$. If $L\ge\max\{2,X\}$ this implies $\delta T\le4R$.

Apply the thinning of §4 at capacity $h=4a$. For an alternative tail calculation, a selected row count $Z$ satisfies $\mathbb E(2a)^Z\le e^{a/2}\le2^a$ by the product formula for independent indicators of total mean at most $1/4$. For integers $z\ge4a$, $z(2a)^{2a}\le(2a)^z$ by induction. Thus $\mathbb E[Z\mathbf1_{\{Z>4a\}}]\le 2^a/(2a)^{2a}\le 1/(16a^a)$. As $K\le m a^a$, the two deletions leave an independent set of size $n\ge m/8$ for some outcome.

Take $\delta=M(D_a(m))/(16T)$. Then $64X\le D_a(m)$. If $X>1$ then $m\ge16$ since $D_a(m)\le2m$, so $n\ge2$. If also $4aX>n$, we have $m/a<32X$ and $1+\log m\le8+\log(1+n)$. Hence $\log(1+n)\ge 32X-8\ge\max\{2,X\}$. In all cases $\delta T\le8R$. This even gives the denominator $128$ for a uniform cap. The weaker $256$ in (11) ensures the existence, for every policy, of a **single fixed** loss list and comparator attaining at least the stated threshold, without assuming the worst case is attained.


## 11. A full range of rates with the same degrees and both integrality gaps

The individual-graph test (7) has a real limitation even if every degree and both LP gaps are supplied. We exhibit a family that interpolates sharply between its two ends. The interpolation parameter counts **how many groups one probe can touch**, although every probe sees the same number of targets.

Let $s\ge256$ be an integer. For each integer $2\le h\le s$ there is a graph $G_h$ on the same labeled vertices with
\[
 d=m=v=s,\qquad \nu=1,\qquad \alpha=s^2,\qquad
 R(G_h,T)\asymp\min\left\{T,\sqrt{KT}+
       \left[\left(s+\frac{s\log s}{h}\right)T^2\right]^{1/3}\right\} . \tag{13}
\]
The constants are absolute for all such $s,h$ and all integer $T\ge1$. The loop set and the in-degree and out-degree at every label agree. For any $h_0\ge2$ and all $h\ge h_0$ in the family, even the family of possible intersections of the probe rows with **each given set of at most $h_0$ targets** agrees, ignoring multiplicities.

Use $s$ groups of $s$ targets, with no outgoing edges from targets. Let $\mathcal B_h$ consist of all $s$-element subsets of the targets that meet at most $h$ groups. Choose a common positive multiple $P$ of the sizes of the $\mathcal B_h$, for instance their product. There are $P$ looped probes and no other vertices apart from the targets, so $K=s^2+P$. Assign $P/|\mathcal B_h|$ probes to each set. Each observes exactly itself and its assigned set. The repetitions equalize degrees. These are distinct actions with separately chosen losses. The family of subsets is transitive on targets under permutations of groups and permutations within groups. Thus every target has $P/s$ observers, every probe has out-degree $s+1$ and in-degree one, and the graphs are weak. Every group can be observed by one probe. No probe sees more than $s$ targets. The packing of weight $1/s$ at each target is feasible, as is the cover by the $s$ whole groups. Any two targets are jointly observable and all targets are independent. This proves the parameter assertions, including $v=m$.

For a nonempty subset of a test set of at most $h_0$ targets, extend that subset to $s$ elements without any other test target. If it spans at least two groups, these groups have enough unused positions since there are at most $s$ test targets in total. For one group we may also use a second. To realize the empty subset any two groups have at least $s$ untested members between them. This proves the intersection assertion.

For the upper bound use (8), taking the $g=s^2$ groups there to be **singletons**. Partition the original groups into $a=\lceil s/h\rceil$ batches of at most $h$ groups. Each batch gives a block. Every set of at most $s$ targets in a block extends to a probe in that block. Thus $D=g/s+a\log(eg/a)\lesssim s+(s/h)\log s$. To see why this applies at finite horizons, use all targets as $S$ in (8), since they are independent. On targets use the two decreasing terms there, divided by $\eta$, adding $\lambda p\log p/\eta$ for any $\lambda>0$. The range numerator is at most $2g/s+a\log(1+g/a)+O(\lambda\log(eK))$. The displayed estimates following (9) apply to **every** target without a threshold or any small-probability remainder. Use the looped regularizer from §2 on the probes. For $\gamma=(D/T)^{1/3}\le1/2$ take $\eta=\gamma^2$ and $\lambda=D/\log(eK)$ in (4). The target terms cost $O(D/\eta+\eta T/\gamma)$, the probes cost $O(\sqrt{KT})$ and exploration costs at most $\gamma T$. Larger $\gamma$ needs only the trivial bound.

For the lower bound, the probes alone give the bandit term by putting loss one at all targets and using independent probe coins as for the isolated actions of §5. Indeed no other action reveals any given probe. Here $P\ge s^2$ since even $\mathcal B_2$ includes the $s$ groups and, for a fixed pair of groups, the $s^2$ distinct exchanges of one member of the first for one of the second. For the term $s$ use the independent targets with row bound $s$ in (5). For the remaining term use the alternatives of §5 with
\[
 \Delta=c\min\{1,(s\log s/(hT))^{1/3}\}.
\]
For a group $b$ count in $H_b$ every play of a probe touching that group, so $\sum_b H_b$ is at most $h$ times the number of probe plays. Generate a full vector of fresh independent coins of the group on each such occasion, revealing only the requested subvector. Unobserved costs can be filled from independent coins of the appropriate means. The stream representation gives the same transcript law as pre-drawn i.i.d. losses since the request precedes its vector. The stopped likelihood argument of §5 uses the first $u$ **full** vectors of each group, where $u=\lfloor(\log s)/(32\Delta^2)\rfloor$. Under the null the first $u$ coins in different member streams are independent, and on a decision to request vector $u+1$ the decision uses no later coin. Both second-moment estimates therefore hold unchanged, even with partial displays and requests touching several groups. Unless null regret already exceeds $\Delta T/2$, average success is bounded by
\[
 2s^{-7/16}+\frac{h\Delta T}{s(u+1)}
 \le 2s^{-7/16}+32c^3<1/2 .
\]
This proves (13) by taking the largest of the three lower bounds.

In particular $h=2$ and $h=s$ give a ratio of order $\log s$ in the cubed large-horizon coefficients with all the listed parameters fixed. Even a growing test size $h_0=o(\log s)$ can leave an unbounded ratio. Formula (13) concerns this family. A general formula for arbitrary probe families remains open.

## 12. Charging overlapping groups

A single probe can inspect parts of many groups. We first give a lower bound where groups may overlap arbitrarily. It includes the logarithmic term of (13) and the star term of (2) without any stopped-stream argument.

Fix any independent $S$. Take any finite list of subsets $B\subseteq S$ of size at least $64$, with weights $w_B\ge0$ satisfying
\[
 \sum_{B:A_j\cap B\ne\varnothing}w_B\le1\qquad\text{for every action }j .
\]
Write $D=\sum_B w_B\log|B|$. Then
\[
 R(G,T)\ \ge\ \frac1{64}\min\{T,(DT^2)^{1/3}\}.                 \tag{14}
\]
In (13) take the original groups with weights $1/h$. The dual constraint counts groups met. It makes no charge per *member* met within a group.

**Proof.** Use the experiments and regret cap $R$ of §10, now on the entire set $S$. Write $H_B$ for the expected number of plays of rows touching $B$ under the null. Set $s=|B|$, $F=1+4\delta^2$ and $u=\lceil\log s/(16\delta^2)\rceil$. For $0<\delta\le1/4$ we have $F^u\le \exp(4\delta^2 u)\le\sqrt{s}\le s/8$. We prove
\[
 \sum_{i\in B} N_i(P_i^-)
 \le T\left(\frac{s}{2}+\frac{s}{u}H_B\right).                  \tag{15}
\]
This bound accounts for the choice of a probe *after* observing earlier displays. Here is a direct potential proof.

Let $x_i\ge0$ be weights on $B$, $Q=\sum_i x_i^2$, $M=\sum_i x_i$, $c=s^2/u$. With $b=0,\ldots,u$ requests remaining put
\[
 P_b(x)=\frac54s^2-cb+(M-s)^2+(2F^b-1)Q .
\]
We have $P_b\ge s^2/4+Q\ge s x_i$ for every $i$, and $P_0\ge s M$ by completing the square. Under a fresh null draw, multiplying all $x_i$ by the corresponding factors $1-2\delta Z_i$ produces $x'$ satisfying
\[
 \mathbb E_0 Q'=FQ,\quad \mathbb E_0(M'-s)^2=(M-s)^2+(F-1)Q,
 \qquad \mathbb E_0 P_{b-1}(x')=P_b(x)+c
\]
for $b\ge1$, by cancellation of the cross terms.

From every fixed history, with $n$ plays left, let $N_i^-$ count future plays of $i$ in expectation under its improvement, and $H$ count future requests touching $B$ in expectation under the null. Induct on $n$ to prove
\[
 s\sum_i x_i N_i^-\le n(P_b(x)+c H).
\]
The claim holds at $n=0$ and is immediate at $b=0$ from $N_i^-\le n$. Otherwise condition on the current play. Its contribution is at most $P_b(x)$. If it touches $B$, express the remaining terms as a null expectation with weights $x'$ and apply induction at $b-1$. The factors on hidden coordinates are legitimate since the future strategy depends on the current draw only through the display. If the play misses $B$, the display law is identical under every one of these improvements and the null, so keep $x,b$. Averaging over the current play gives at most
\[
 P_b(x)+(n-1)(P_b(x)+c H)\le n(P_b(x)+c H).
\]
The extra $c$ from a touch accounts precisely for the current request. At the initial history with all $x_i=1$, $b=u$, we have $P_u\le s^2/2$, proving (15).

If $4R\le\delta T$ then all $N_i(P_i^-)\ge3T/4$, hence $H_B\ge u/4\ge(\log s)/(64\delta^2)$. Weight and sum over blocks. The expected total charge is at most the expected number of outside plays, at most $2R$ under the null. Therefore $D\le128\delta^2 R$. For $D>0$ choose $\delta=M(D)/(16T)$ in the notation of §10. Then $4096\delta^3 T\le D$, contradicting $4R\le\delta T$. This proves (14).

## 13. A double-logarithmic comparison for individual graphs

The number of different patterns a single observation can have on an independent set also matters. We give an individual-graph estimate combining a capped likelihood argument with a regularizer designed for the resulting packing functional. It improves the general logarithmic uncertainty in the **cubed** coefficient to at most a double logarithm. We exhibit examples on which the lower functional loses the full double logarithm.

Let $P$ be the maximum, over independent sets $S$, of the number of **distinct** sets $A_j\cap S$ as $j$ ranges over the actions. Let $\lambda=\log(16P)$, $\log_+ u=\max(0,\log u)$, and put
\[
 \mathcal D=\max_{\substack{S\ {\rm independent}\\ z\ge0,\ {\rm supp}(z)\subseteq S\\
                   \sum_{i\in A_j} z_i\le 1\ \forall j}}
      \sum_{i:z_i>0} z_i\left(1+\log_+\frac1{\lambda z_i}\right),\qquad
 J=1+\log\lambda+\log\left(1+\log_+\frac{\alpha}{\lambda\mathcal D}\right).
\]
A zero coordinate has contribution zero by continuity. In particular $1\le v\le\mathcal D\le\alpha$ since the summand is nondecreasing on $[0,1]$ and equals one at one. All optimizations involve only the given finite graph. For every weak graph,
\[
 R(G,T)\gtrsim M(\mathcal D),\qquad
 \mathcal D\lesssim C_-(G)\le C_+(G)\lesssim J\mathcal D,\qquad
 J=O(1+\log\log(eK)).                                             \tag{16}
\]
Only the lower bound in this display is asserted at every horizon. Compare (7). Here both ends use the same functional of the row patterns, without replacing the graph by a worst case at a given domination number. One may still take the maximum of the lower bounds and the minimum of the upper bounds throughout the paper.

### Lower bound via simultaneous control of all rows

Fix $S,z$ in the maximization. The $v$ term follows from (5) and the witness pair case of §10. For $i$ with $z_i>0$ set
\[
 B_i=\max\left\{1,\min\left\{\frac1{2\lambda z_i},\frac1{\sqrt{z_i}}\right\}\right\},
 \qquad w_i=z_i\log B_i,\qquad W_0=\sum_i w_i .
\]
Here and below we omit zero coordinates. We have
$\log_+(1/(\lambda z_i))\le\log2+2\log B_i$ and
$w_i B_i\le\sqrt{z_i}\log(1/\sqrt{z_i})\le1/e$.
It therefore suffices to prove a bound with $W_0$ in the case $W_0\ge4v$. Only indices in $I=\{i:B_i>1\}$ contribute to it.

Use exactly the null and improved laws of §10. Let $J_0$ be the learner's play at an independent uniform round. Under the null, start $X_i=1$ for $i\in I$. Each time a play observes $i$, multiply $X_i$ by $1-2\delta Z_i$ using that displayed sign. Freeze this coordinate the first time it reaches $B_i$. Also freeze **all** coordinates on the first occasion after an update when some row has
\[
 \sum_{i\in I\cap A_j} z_i X_i>6.                                  \tag{17}
\]
Denote this exceptional event by $E$. Include frozen coordinates in (17). Each $X_i$ at termination is the likelihood ratio of $P_i^-$ against $P_0$ on the history stopped at its first freeze or at $T$. Indeed the action kernel cancels, and the fresh sign tilt affects the display only on a hit. The independent uniform index can be sampled at the start. In particular likelihood transfer applies to all events measurable by the corresponding stop.

For every fixed subset of $I$ the product of its coordinates is a null martingale. Given the past and the current action, the coordinates to update are known and their multipliers are independent with mean one. In particular, for each row the product
\[
 \prod_{i\in I\cap A_j}(1+\lambda z_i X_i)
\]
has terminal expectation at most $e^\lambda$, by expansion and row feasibility. Also $X_i\le(3/2)B_i$ so $\lambda z_i X_i\le3/4$. On (17) this product exceeds $e^{3\lambda}$ by $\log(1+x)\ge x/2$ on $[0,1]$. The global freeze retains that inequality at the terminal time. There are at most $P$ different products. Thus $P_0(E)\le P e^{-2\lambda}\le1/256$.

Suppose $R\le\delta T/8$. Then $P_i^-(J_0=i)\ge7/8$. Write $F_i$ for reaching the individual threshold, including a simultaneous global stop. On $F_i^c\cap E^c$ the full transcript likelihood is below $B_i$. On $F_i^c\cap E$ the first freeze is global and its occurrence with $F_i^c$ is known at that stop. Thus
\[
 P_i^-(F_i)\ge 7/8-B_i P_0(J_0=i)-\mathbb E_0[X_i\mathbf1_E].
\]
No claim about a full-horizon likelihood after an early freeze is needed. By the product martingales and the overshoot bound,
\[
 \mathbb E_0\left(\sum_i w_i X_i\right)^2
 \le W_0^2+\tfrac32\sum_i w_i^2 B_i\le W_0^2+W_0 .
\]
Weighting the preceding probability bound and using Cauchy–Schwarz gives
$\sum_i w_i P_i^-(F_i)\ge 7W_0/8-1/e-\sqrt{W_0^2+W_0}/16$.
Since $X_i\log X_i\ge-1/e$ and $W_0\ge4v\ge4$, we obtain
\[
 \sum_{i\in I} z_i\mathbb E_0[X_i\log X_i]
 \ge \sum_i w_i P_i^-(F_i)-v/e\ \ge\ W_0/2 .
\]
For the opposite inequality, the expected increase of $X_i\log X_i$ at an update is at most $4\delta^2 X_i$ with $X_i$ its value just before the update. This follows from $\log y\le y-1$ and the first two moments of the multiplier. A chosen row costs at most $24\delta^2$ in the weighted sum by (17) before the update. Plays in $S$ cost zero by independence. Under the null the expected number of outside plays is at most $2R$, hence $W_0/2\le48\delta^2 R$. Taking $\delta=M(W_0)/(16T)$ contradicts $R\le\delta T/8$. This proves the lower bound in (16).

### A regularizer and a matching choice of design

For any nonempty independent $S$ and positive numbers $w_i$ on it, let $\mathcal Z(S)$ denote its feasible packings in the definition of $\mathcal D$. For a distribution $\mu$ over plays write $r_i=\sum_{j:i\in A_j}\mu_j$. We use the identity
\[
 \min_\mu\sum_{i\in S}\frac{w_i}{r_i}
   =\max_{z\in\mathcal Z(S)}\left(\sum_{i\in S}\sqrt{z_i w_i}\right)^2.       \tag{18}
\]
Cauchy–Schwarz and $\sum_i z_i r_i\le1$ give one inequality. The minimum is attained with all $r_i>0$ by compactness and visibility, using cost $+\infty$ at a zero rate. Write $C$ for its value. Differentiating at a minimizer towards each pure play shows that $\sum_{i\in S\cap A_j} w_i/r_i^2\le C$. So $z_i=w_i/(Cr_i^2)$ is feasible and achieves equality.

Define
\[
 w(x)=\frac{x}{\mathcal D}\left(1+\log_+\frac1{\lambda\mathcal D x}
                              +\mathcal D x\right),\qquad x>0 .
\]
It is increasing, since even the term $x(1+\log_+(1/(\lambda\mathcal D x)))$ is nondecreasing. Let $H(1)=H'(1)=0$, $H''(p)=1/w(p+1/\alpha)$ on $[0,1]$. A continuous second derivative suffices for (4). The maximum absolute slope is bounded by
\[
 \mathcal D\int_{\mathcal D/\alpha}^{\infty}
       \frac{dy}{y(1+\log_+(1/(\lambda y))+y)}
 \le\mathcal D J .
\]
Indeed the part up to $1/\lambda$ costs at most $\log(1+\log_+(\alpha/(\lambda\mathcal D)))$ inside the integral, the part between $1/\lambda$ and 1 costs at most $\log\lambda$, and the remainder costs at most 1. As $H$ is decreasing, the range of its sum on the simplex is at most $\mathcal D J$.

Use the set $S$ of large loopless contenders from §6, and put $x_i=p_i+1/\alpha$, $w_i=w(x_i)$. Then $\sum_{i\in S}x_i\le2$. For every $z\in\mathcal Z(S)$,
\[
 \sum_{i\in S}\sqrt{z_i w_i}\le\sqrt2+1+2 .
\]
To check this, omit the zero coordinates of $z$ and use
\[
 1+\log_+\frac1{\lambda\mathcal D x_i}
 \le 1+\log_+\frac1{\lambda z_i}+\log_+\frac{z_i}{\mathcal D x_i}.
\]
Separate the three terms in the resulting square root by subadditivity. The first costs at most $\sqrt2$ by Cauchy–Schwarz and the definition of $\mathcal D$. The second costs at most $\sum_i z_i/\mathcal D\le1$ since $\mathcal D x_i\log_+(z_i/(\mathcal D x_i))\le z_i$. The last costs $\sum_i x_i\sqrt{z_i}\le2$.

Use $H_i(p)=H(p)+\sqrt{\tau}\,p\log p$, $\tau=\sqrt\gamma$. Half of exploration is uniform, the rest uses the minimizer in (18) on $S$, arbitrarily if $S$ is empty. Thus the variance sum on $S$ is at most $2(\sqrt2+3)^2/\gamma$. On small loopless vertices the inverse curvature is at most $\sqrt\tau$, and on large loopless vertices outside $S$ it is bounded while $q_i\ge\tau/2$. This costs $o(1)/\gamma$ in total at fixed $G$ as $\gamma\to0$. Use (4) with range $\mathcal D J+o(1)$ before scaling, $\gamma=(\mathcal D J/T)^{1/3}$ and $\eta=\gamma^2$. This proves (16). If $U$ is independent, take $S=U$ throughout. In this case $\alpha=|U|$, and one may take an arbitrarily small positive entropy coefficient, for example $1/\log(eK)$. There is no loopless variance cost outside $S$ and the upper bound is
\[
 R(G,T)\lesssim\min\{T,\sqrt{KT}+(\mathcal D J T^2)^{1/3}\}
\]
at all horizons.

### An alternative when the loopless targets are independent

For independent $U$ one can also replace $\mathcal D J$ in the last upper bound by
\[
 \mathcal H=\max_{z\in\mathcal Z(U)}\sum_{i:z_i>0} z_i(2+\log(1/z_i))
 \le (2+\log\lambda)\mathcal D.
\]
This version has no iterated-log term involving $\alpha$. In particular if the number of distinct observation patterns is bounded it matches the lower bound for the asymptotic coefficient up to a constant. More generally the gap is bounded by a constant whenever $v\log\lambda=O(\mathcal D)$, by $\mathcal H\le2\mathcal D+v\log\lambda$.

An optimizer $z^*$ is strictly positive, since moving a little towards a positive feasible vector has infinite directional derivative if any coordinate vanishes. Put $\ell_i=1+\log(1/z_i^*)$ and $L=\sum_i \ell_i z_i^*$. The directional derivative towards every feasible $z$ gives $\sum_i \ell_i z_i\le L$. LP duality for covering demands $\ell_i$ supplies a probe distribution giving every $i$ observation probability at least $b_i=\ell_i/L$. Set $c_i=b_i z_i^*$, so $\sum_i c_i=1$. Use the §2 split between this distribution and sampling a target from $p$ and playing its observer. Take
\[
 H_i(p)=-f((p+c_i)/b_i)+p\log p/\log(eK).
\]
The absolute slope of the first term is at most $\log(1+1/z_i^*)/b_i\le L$. Its inverse curvature is $(p+c_i)(p+c_i+b_i)$, and $q_i\ge\gamma(p_i+b_i)/2$. Since $c_i\le b_i$, the variance sum is at most $4\sum_i(p_i+c_i)/\gamma\le8/\gamma$. The range bound is $L+1\le2\mathcal H$. Apply (4).

### The lower functional itself can lose a double logarithm

The distinction between (14) and (16) is real. Take the family (13) at $h=2$. Already across one pair of groups there are $\binom{2s}{s}\ge2^s$ patterns, so $\lambda\ge s\log2$. Each group is contained in a row, hence every feasible $z$ has mass at most one there. Each coordinate contributes at most $1/(e\lambda)$ beyond its linear part, by maximizing $z\log(1/(\lambda z))$ on $(0,1/\lambda]$. Consequently $\mathcal D\asymp s$ whereas $C_-\asymp C_+\asymp s\log s$ by (13) or the group lower bound and (7). Here $P\le1+\binom{s^2}{s}$, so $J\asymp\log s$. At $h=s$ the same order of $\mathcal D$ coexists with $C_+\asymp s$. An improvement to a constant comparison in (16) would require more than sharpening the constants of its lower bound.
