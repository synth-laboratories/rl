# Learning long-run variance with a constrained Poisson solution

For stationary rewards in one trajectory, the size of the Poisson solution bounds the long-run variance. It need not bound how hard it is to learn what fraction of time the chain spends in a region producing variance. The change arises between two and three states.

## Statement

The [archived question](../../../questions/FRL-068/v1) puts uniform constraints on a direction of [Agrawal, Prashanth and Maguluri, §6](https://arxiv.org/pdf/2409.05733v2#page=25). On $S\ge2$ states let $P$ be an unknown irreducible aperiodic kernel with stationary law $\pi$. Write $g=f-\pi f$ for the centered reward, $|f|\le1$. Fix $a,B>0$ and impose
$$
v^\top D_\pi(I-P)v\ \ge\ a\sum_i(v_i-\bar v)^2\quad\text{for every }v,\qquad
(I-P)V=g,\quad\bar V=0,\quad \|V\|_2\le B.
$$
A bar denotes the unweighted mean across states. The inequality is equivalent to the restriction on the sum-zero subspace, since constants drop from both sides. Observe $X_0,\ldots,X_n$ and their rewards with $n\ge1$. The target $\kappa$ is the limiting variance per step of the accumulated rewards. Let $R_n(S,a,B)$ be the minimax expected absolute error, allowing an arbitrary initial state.

Set
$$
b=\min(B,1/a),\qquad d=\max(1,b),\qquad r=b\min(1,b).
$$
**Theorem.** If $aS\le1/8$, then, with universal constants,
$$
R_n(S,a,B)\asymp r\min\{1,\sqrt{D/n}\},\qquad
D=\begin{cases}d&S=2,\\ 1/a&S\ge3.\end{cases}
$$
One may use $2^{-17}$ and $4096$ as the two comparison constants. In particular the number of transitions needed at precision $\varepsilon\le 2^{-18}r$ is of order $D r^2/\varepsilon^2$. The upper bounds hold for every nonempty class. Two further lower bounds cover the entire feasible range. Write $e=1-a$. In two states $0<a<1$ and
$$
 R_n(2,a,B)\ge 2^{-13}r\min(e,\sqrt{ed/n}).
$$
Consequently accuracy $\varepsilon<2^{-13}re$ requires at least $2^{-26}edr^2/\varepsilon^2$ transitions. In $S\ge3$ states, $0<a\le1/(S-1)$ and
$$
 R_n(S,a,B)\ge 2^{-12}\min(1,B^2/S)/\sqrt n.
$$
Thus $n\ge2^{-24}\min(1,B^2/S)^2/\varepsilon^2$ is necessary. In the regime $aS\le1/8$ use also the first display of the theorem. The necessary bound there is $n\ge 2^{-34}D r^2/\varepsilon^2$ at the indicated precisions. We prove a further dependence on the slack from the feasibility boundary at the end.

At $B=1$ a two-state chain can mask only a small amount of variance by slowing its transitions. With three states the chain can spend long periods outside a region with substantial local reward fluctuations, while the reward itself has conditional mean zero in each region at stationarity.

## Upper bound in any dimension

For any nonempty class $a\le1/(S-1)$ by summing the Dirichlet tests on singleton indicators. Set $h=2/a$, $u=\min(B,h)$, $w=\min(1,u)$ and $s=uw$. Applying the Dirichlet inequality to $V$ gives $a\|V\|_2^2\le 2\|V\|_2$. Thus $\|V\|_\infty\le u$, $|g|\le2w$, and $u^2\le sh$. The target, defined by the stationary variance limit, is the same for every initial state. Indeed put $M_n=\sum_{i<n}(V(X_{i+1})-PV(X_i))$. Its increments are orthogonal martingale differences. The centered reward sum differs from it by $V(X_0)-V(X_n)$, uniformly bounded. Hence the normalized variances differ by a term vanishing by Cauchy–Schwarz. By convergence of Cesàro means in a finite irreducible chain, $n^{-1}E M_n^2$ tends to $\pi[PV^2-(PV)^2]$. Stationarity replaces $PV^2$ by $V^2$ inside this expectation. Thus
$$
0\le\kappa=\pi[V^2-(PV)^2]=\pi[g(V+PV)]\le4s.
$$

Fix a state $z$. The estimator will take $z=X_0$, conditioning on the actual starting state. Expected time to hit $z$, counting time zero, defines a vector $t$ with $t_z=0$ and $(I-P)t=1$ off $z$. If $t_*=\max_i t_i$, then $at_*^2/2\le t^\top D_\pi(I-P)t=\pi t\le t_*$. For a return starting at $z$, the expected time is $1/\pi_z\le h$ by the singleton test. Thus the largest expected strictly positive wait is at most $h$.

Start at $z=X_0$ and label the return times $T_0=0,T_1,T_2,\ldots$ in order. A complete cycle starts at $T_{j-1}$ and ends at $T_j\le n$. Count its rewards up to but excluding the right endpoint. We work conditionally on $X_0$ throughout, so the successive pairs of lengths and rewards are independent and identically distributed by the strong Markov property. For one such cycle let $L$ be its length, $m=EL$, $Y$ its reward, $D_0=Y-(\pi f)L$. We use
$$
E L^j\le j!m h^{j-1},\quad E D_0=0,\quad E D_0^2=m\kappa .
$$
If $C=C(Y,L)$ is centered, then for $S_C$ its sum over complete cycles ending by $n$,
$$
E S_C^2\le4(n+h)E C^2/m.
$$
Indeed including the last crossing cycle makes inclusion of each draw predictable. The second moment and expected sum of squares of that extended sum equal the expected count times $EC^2$. Its expected length is at most $n+h$. Remove the final term using the sum of squares. This remains valid with zero visits. For clarity, every initial state has finite mean positive wait $\tau$ to $z$ by irreducibility and a uniform positive chance of a visit in a fixed finite block. Telescope the power $\tau^j$ to bound it by $j\sum_{i<\tau}(\tau-i)^{j-1}$. On survival to time $i$ the residual wait has the law from $X_i$, so induction gives $E_x\tau^j\le j!h^{j-1}E_x\tau$. Apply this at $z$. The expected occupation measure of a cycle has total mass $m$ and is invariant because its endpoints coincide. Hence it is $m\pi$. The centered reward sum equals the stopped sum of the Poisson martingale differences because the boundary term vanishes. Orthogonality, summability by the mean length bound and the occupation measure now give the mean and second-moment identities.

**A fourth moment retaining the size of the signal.** We claim $E D_0^4\le4064s^2 m h$.

Start a fresh cycle. Let $\xi_i=1_{\{i<L\}}(V(X_{i+1})-PV(X_i))$, $a_i=E_i\xi_i^2$, where $E_i$ conditions through time $i$. Write $M_i=\sum_{j<i}\xi_j$ and $A=\sum a_i$. Then $M_\infty=D_0$, $EA=m\kappa$. Given any history through $i$,
$$
E_i\sum_{j\ge i}a_j\le u^2+4sh\le5sh.
$$
On an unfinished cycle use $PV^2-(PV)^2=(PV^2-V^2)+g(V+PV)$. The first difference telescopes in expectation, and the residual mean duration is at most $h$. Hence $EA^2\le 10sh\,EA$ by expanding the square by its earlier index.

Expand $M_{i+1}^4-M_i^4$ and condition on the history. The linear term vanishes, $|E_i\xi_i^3|\le 2u a_i$, and $E_i\xi_i^4\le4u^2a_i$. The absolute cubic contribution is at most $(4M_i^2+4u^2)a_i$. Since $M_i^2\le E_i D_0^2$, summation gives
$$
ED_0^4\le10E[D_0^2 A]+8u^2 EA\le\tfrac12 ED_0^4+50EA^2+8u^2 EA.
$$
All moments exist by bounded increments and the cycle-length moments. Rearrange and use $EA\le4sm$ to obtain the stated constant.

**Estimator.** Give the answer zero if $n<h$ or $W=\sum L_j<n/2$. Otherwise put $\widehat\mu=\sum Y_j/W$ and use
$$
\min\left(4s,\ \frac1W\sum_{T_j\le n,\ j\ge1}(Y_j-\widehat\mu L_j)^2\right).
$$ For $n\ge h$ the event $W<n/2$ has probability at most $8h/n$ by applying Markov's inequality to the two waits at the beginning and at $\lceil3n/4\rceil-1$. Its contribution to risk is at most $32s\sqrt{h/n}$.

Use centered cycle sums $S_1$ and $S_2$ for $D_0$ and $D_0^2-\kappa L$ respectively. Then
$$
ES_1^2\le32ns,\quad ES_2^2\le8n\cdot4096s^2h,\quad E\sum L_j^2\le4nh.
$$
For the middle bound, $(D_0^2-\kappa L)^2\le D_0^4+\kappa^2L^2$ and $4064+32=4096$. For the last, include the crossing cycle.

On $W\ge n/2$ the impact of the true-mean-centered term on the clipped estimate is bounded by $|S_2|/W$. For estimating the centering constant itself, apply the reverse triangle inequality to the Euclidean norm of the vector of cycle sums divided by $\sqrt W$. Squaring this norm after clipping it to $[0,2\sqrt s]$ is $4\sqrt s$-Lipschitz. The extra cost is at most
$$
4\sqrt s\,\frac{|S_1|}{W}\sqrt{\frac{\sum L_j^2}{W}}.
$$
The expectations of the two bounds on this event are at most $2\sqrt{8\cdot4096}\,s\sqrt{h/n}$ and $128s\sqrt{h/n}$ by Cauchy–Schwarz. Since $s\le4r$, $h=2/a$, and $4s$ is also a deterministic bound, this proves the stated upper bound for $S\ge3$.

## A faster estimator on two states

Write $p=P_{01},q=P_{10},k=p+q$, $t=p/k$, $v=t(1-t)$ and $c=|f(1)-f(0)|$. The eigenvalue on the stationary-centered functions is $1-k$. Hence $\kappa=c^2 v(2/k-1)$. Also $a\le2pq/k\le k/2$ and $\|V\|_2=c/(\sqrt2 k)$. Thus $\ell=\max(2a,c/(\sqrt2 B))\le k$.

Let $U$ be the fraction of indices $0,\ldots,n-1$ in state one, $\widehat v=U(1-U)$ and $F$ the fraction of the $n$ transitions changing state. Use zero when $\widehat v=0$. Otherwise both rewards have been seen and the estimator is
$$
\widehat\kappa=c^2\left[\frac{4\widehat v^2}{F\vee(2\ell\widehat v)}-\widehat v\right].
$$
It is harmless to project onto the nonnegative half-line. For every record,
$$
|\widehat\kappa-\kappa|
\le c^2\left[(2/k+1)|\widehat v-v|+\frac{|2k\widehat v-F|}{k\ell}\right].
$$
Indeed the denominator truncation moves $F$ toward $2k\widehat v$, and one can compare first with $2\widehat v/k$. The inequality includes the zero case.

The difference between each next state and its conditional expectation has conditional variance at most $k$. Summing these differences gives $X_n-X_0+nk(U-t)$. Therefore $E|U-t|\le2/\sqrt{nk}$ by Cauchy–Schwarz when $nk\ge1$ and by boundedness otherwise. Likewise
$$
E|F-(1-U)p-Uq|\le\sqrt{k/n}.
$$
Since $(1-t)p+tq=2kv$ and $|\widehat v-v|\le|U-t|$, it follows that $E|2k\widehat v-F|\le7\sqrt{k/n}$. The risk is at most $15c^2/(\ell^{3/2}\sqrt n)$. It is also at most $2c^2/\ell$ deterministically, using $\widehat v,v\le1/4$ and $\ell\le2$.

Finally $c^2\le \min(4,2B^2\ell^2)$. When $B\le1$ use the second bound and $\ell\le2$. For $1<B<1/a$ split at $\ell=1/B$ and for $B\ge1/a$ use $\ell\ge2a$. These give $c^2/\ell\le4r$ and $c^2/\ell^{3/2}\le4r\sqrt d$ throughout. This proves the two-state upper bound.

## Lower bounds

Each pair has the same fixed starting point and the same observable rewards throughout. By the chain rule, the trajectory KL divergence is bounded by $n$ times the largest one-step KL divergence. We upper bound KL by the chi-squared divergence, divide using the probabilities in the **second** law and omit entries zero in both. If KL is at most $1/8$, then total variation is at most $1/4$ by Pinsker. Testing by the nearer parameter transfers a separation $G$ in $\kappa$ to maximum mean absolute error at least $3G/16$. The result also holds for randomized estimators. Given the path, take the conditional mean of the estimate, which cannot increase absolute risk by Jensen. Infinite risk already implies the bound.

**Two states.** Suppose $aS\le1/8$. Use two symmetric chains with flip probabilities $q_0=\max(a,1/(4d))$ and $q_1=(1+\delta)q_0$ for $\delta=\min(1,\sqrt{d/n})/8$. Then $1/(4d)\le q_0\le 1/d$, $q_0\le1/4$ and $q_1<1/2$. Set rewards $\pm t_0$ for $t_0=\min(1,b)/8$. The Dirichlet constant of either is its flip probability and $\|V\|_2=t_0/(\sqrt2 q)\le B$. KL is at most $2n q_0\delta^2\le1/32$. As $\kappa=t_0^2(1/q-1)$, the separation is at least $t_0^2 d\delta/2=r\delta/128$.

**Three or more states.** Again let $aS\le1/8$. Use two active states $+,-$, a hub $z$ and $S-3$ leaves. Give rewards $t_0,-t_0$ at the active states and zero elsewhere. Put $C=1+4a(S-3)$, $q=1/(8d)$. For $x\in[1/2,5/8]$ let $v_x=4a Cx/(1-x)$. The rows are as follows.

* From an active state jump to the other with probability $q$, to the hub with probability $4a$ and otherwise stay.
* From the hub send $v_x/2$ to each active state, $4a$ to each leaf and keep the rest.
* A leaf goes to the hub with probability one.

This is an irreducible aperiodic chain. Since $C\le3/2$ and $4a\le v_x\le10a$, the hub stays with probability at least $1/2$. The reversible law assigns $x/2$ to each active state, $(1-x)/C\ge1/4$ to the hub and $4a(1-x)/C$ to each leaf. The flow on every hub edge is at least $a$, so
$$
v^\top D_\pi(I-P)v\ge a\sum_i(v_i-v_z)^2\ge a\sum_i(v_i-\bar v)^2.
$$

The reward is an eigenfunction with eigenvalue $1-\lambda$, where $\lambda=4a+2q$. Since $ad\le1$, $1/(4d)\le\lambda\le17/(4d)$, and also $\lambda\le5/12$. Thus $V=f/\lambda$ has norm at most $4\sqrt2\,dt_0\le B$, and
$$
\kappa(x)=x t_0^2(2/\lambda-1).
$$
Take $x_0=1/2$ and $x_1=1/2+\delta$ for $\delta=\min(1,1/\sqrt{na})/64$. The separation is at least $\delta t_0^2\cdot4d/17=\delta r/272$. Only the hub row differs, with $v_{x_1}-v_{x_0}=8a C\delta/(1-x_1)\le32a\delta$. Its chi-squared divergence is at most
$$
(32a\delta)^2(1/(4a)+2)\le 342a\delta^2,
$$
as $a\le1/24$. Thus the trajectory KL divergence is at most $342/4096<1/8$. The claimed constant follows.

This construction keeps both the shape of the Poisson solution and the actual values of $V$ fixed as it changes the amount of time spent in the active region. Sharpness of a lower bound entirely from an eigenmode near one would miss this effect.

## Two states throughout the feasible range

The nonempty range is precisely $0<a<1$. At equality the transition must alternate. Every smaller value is attained by a symmetric flipping chain. Throughout the nonempty range
$$
2^{-13} r\,\min(1-a,\sqrt{(1-a)d/n})
\ \le R_n(2,a,B)\le\
4096 r\,\min(1-a,\sqrt{(1-a)d/n}).
$$

For the lower bound repeat the two-state construction with
$$
q_0=\max(a,1/(4d)),\quad
\delta=\min(1-a,\sqrt{(1-a)d/n})/8,\quad q_1=(1+\delta)q_0.
$$
Again $1/(4d)\le q_0\le1/d$. Now $1-q_0\ge3(1-a)/4$, so $1-q_1\ge5(1-a)/8$. The Poisson constraint follows as before and the trajectory KL is at most $8n q_0\delta^2/(5(1-a))\le1/40$. The separation is at least $r\delta/128$ and the testing argument gives the lower bound.

For the upper bound when $a\le1/2$, the previous two-state proof gave the separate bounds $8r$ and $60r\sqrt{d/n}$. When $a>1/2$, $d\le2$, $k\ge2a>1$, $\ell>1$ and $c^2\le8r$. Write $e=1-a$. The probability of staying at either state is at most $2-k\le2e$. Thus $\kappa\le c^2(2-k)/(4k)\le4re$. Use zero for $ne<1$. Otherwise use the same estimator as before. Both martingale differences in that proof have conditional variances at most $2e$. Consequently
$$
E|U-t|\le\frac{\sqrt{2ne}+1}{nk}\le3\sqrt{e/n},
\qquad
E|F-(1-U)p-Uq|\le\sqrt{2e/n}.
$$
Using $2k+|p-q|\le5$ gives $E|2k\widehat v-F|\le17\sqrt{e/n}$. The deterministic comparison then bounds the risk by $208r\sqrt{e/n}$. The switch at $ne=1$ gives the claimed upper bound even when $n<d/e$.

## Three or more states including the endpoint

The nonempty range is precisely $0<a\le1/(S-1)$. The trace bound gives necessity. Even at the endpoint a directed circulation can change the long-run variance. Throughout this range
$$
 R_n\ \ge\ \frac{\min(1,B^2/S)}{4096\sqrt n}.
$$

Set $m=\lfloor S/3\rfloor$ and pick three groups of $m$ states each. Let $A$ equal $+1$ on edges from a group to its successor cyclically, $-1$ on the reverse edges and zero everywhere else. Use
$$
P_{ii}=0,\qquad P_{ij}=(1+cA_{ij})/(S-1)\quad(i\ne j),
$$
for $c_0=1/4$ and $c_1=c_0+1/(8\sqrt n)$. Both chains move with positive probability between every two distinct states, so are irreducible and aperiodic. Stationarity is uniform. The skew part disappears from the quadratic form, giving $\Delta_1=1/(S-1)$.

Take rewards $t,-t,0$ on the three groups, zero elsewhere, for $t=\min(1,B/\sqrt S)$. On the plane of vectors constant on each group with sum zero and supported on their union, $A^2=-3m^2 I$. Therefore, writing $\rho=3m^2/S^2\in[3/25,1/3]$, we have
$$
 V=\frac{S-1}{S}\frac{f+(c/S)Af}{1+\rho c^2},\qquad
 \|V\|_2\le \|f\|_2\le B,\qquad
 \kappa(c)=\frac{2m}{S}t^2\left(\frac{2(S-1)}{S(1+\rho c^2)}-1\right).
$$
The final identity uses $\kappa=\pi[g(2V-g)]$ and skew symmetry. The chi-squared divergence of any row is at most $2(c_1-c_0)^2$. The record KL is at most $1/32$. The separation is at least
$$
 \frac25\cdot\frac43\cdot\frac{3}{25}\cdot
 \frac{1}{16\sqrt n}\cdot\frac{9}{16}t^2
 \ \ge\ \frac{t^2}{500\sqrt n},
$$
using $c_1^2-c_0^2\ge1/(16\sqrt n)$ and $1+\rho c_i^2\le4/3$. Apply the testing bound above. This result uses the permission for nonreversibility. At the endpoint a reversible kernel would be uniquely determined. Indeed the trace bound forces equality in every singleton test and zero holding probability at every state. The symmetric part of $D_\pi(I-P)$ then has all its eigenvalues on the sum-zero subspace equal to $1/(S-1)$. Its diagonal forces uniform stationarity. Under reversibility the symmetric part gives the whole matrix.

## A reversible family with adjustable slack

Write $\sigma=1-a(S-1)$ for the slack. When $\sigma\ge24a$ the following extra lower bound holds on three or more states. Let $d'=\min(d,\sigma/(24a))$ and $r'=d'\min(1,B)^2$. Then
$$
 R_n\ \ge\ 2^{-16}\sigma r'\min(1,\sqrt{\sigma/(an)}).
$$

Assign mass $x$ to each of two active states and $y=3h_0+\sigma-2x$ to a hub, with $h_0=a(S-1)/S$ at each other state. Use $x_0=\sigma/8$ and $x_1=x_0(1+\delta)$, where
$$
\delta=\min(1,\sqrt{\sigma/(an)})/16.
$$
These are positive probability distributions. Use symmetric stationary flows $a/S$ on every off-diagonal edge except the active pair, where each directional flow is $xq$ for $q=1/(8d')$. Keep the residual mass on the diagonal. For the active states the total off-diagonal transition probability is $q+w$ with $w=(S-2)a/(Sx)\le8a/\sigma\le1/(3d')$. For the hub it is $h_0/y\le2a/\sigma$, and the other states never stay. Thus the kernel is irreducible and aperiodic. Since $xq\ge3a/8\ge a/S$, comparison with the complete-graph flows gives the required Dirichlet bound.

Use rewards $\pm t$ on the active pair and zero elsewhere, $t=\min(1,B)/8$. The reward is a mean-zero eigenfunction with $\lambda=1-\lambda_P=2q+w$ between $1/(4d')$ and $7/(12d')$. The Poisson norm is at most $4\sqrt2\, d't\le B$. As $x$ increases, $\lambda$ decreases, so
$$
 \kappa(x_1)-\kappa(x_0)
 \ \ge\ 2(x_1-x_0)t^2(2/\lambda(x_0)-1)
 \ \ge\ \sigma\delta r'/256.
$$

Only the active and hub rows differ. Within each row, the probability $z$ of taking an ordinary outgoing edge (flow $a/S$, excluding the active pair) changes, its conditional destination stays uniform, and the residual diagonal changes by the opposite amount. The fixed flip probability in an active row drops out. In both rows $z_1\le8a/\sigma$, the diagonal under the second law is at least $1/2$, and $|z_0-z_1|\le\delta z_1$. The last inequality follows from the relative changes of $x$ and $y$, measured against the old values. Thus the row chi-squared cost is at most $\delta^2(z_1+2z_1^2)\le16a\delta^2/\sigma$, giving record KL at most $1/16$. Testing gives the result.

Combining these lower bounds makes the interior rate valid, with constants depending only on $\sigma_0>0$, whenever $\sigma\ge\sigma_0$. Indeed if $\sigma\ge24a$, then $d'\ge\sigma d/24$ and $r'\ge\sigma r/24$. In the other case $a>\sigma_0/24$, so $S\le 1+24/\sigma_0$ and $r\le(24/\sigma_0)\min(1,B)^2$. The circulation bound suffices. Sharp dependence as $\sigma$ tends to zero jointly with growing $S$ is left open. The two lower bounds quantify distinct obstructions, one from the stationary mass of a fluctuating region and the other from the direction of transitions at exactly fixed stationary law.

In particular, when $\sigma\ge24a$ and $\varepsilon<2^{-16}\sigma r'$, the last construction gives the necessary bound
$$
 n\ge \frac{\sigma^3(r')^2}{2^{32}a\varepsilon^2}.
$$
Each sample bound is a necessary condition. Where two or more apply one may take the largest.
