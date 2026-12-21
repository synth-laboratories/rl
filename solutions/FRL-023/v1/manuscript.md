# A last-iterate Q-learning lower bound for every predetermined scalar schedule

**No.** Changing the shared scalar schedule in advance cannot beat the worst-case lower bound in [FRL-023](../../../questions/FRL-023/v1/). We use a three-state restriction of [Li, Cai, Chen, Wei and Chi’s construction](https://arxiv.org/pdf/2102.06548v4#page=14). Their [Remark 8](https://arxiv.org/pdf/2102.06548v4#page=10) asks about arbitrary learning rates. The result below covers the predetermined case, including nonmonotone schedules.

## Statement

For every $3/4\le\gamma<1$ let $D=(1-\gamma)^{-1}$. There is one discounted MDP with three states, two actions and known rewards in $[0,1]$ such that, for every integer $T\ge D^2$ and every deterministic sequence $\eta_0,\ldots,\eta_{T-1}\in[0,1]$,

$$
\max_s\mathbb E\bigl[(V_T(s)-V^\star(s))^2\bigr]
\ \ge\ \left(\frac{e^{-6}}{43008}\right)^2 \frac{D^4}{T}.
$$

The initial table is zero. At each round $i$ draw a fresh independent successor $S_i(s,a)$ for every pair and set, simultaneously,

$$
Q_{i+1}(s,a)=(1-\eta_i)Q_i(s,a)+\eta_i\bigl(r(s,a)+\gamma V_i(S_i(s,a))\bigr),
\qquad V_i(s)=\max_a Q_i(s,a).
$$

The order is maximum of expectations. The hard model is fixed once $\gamma$ is fixed. We place no further constraint on how the deterministic steps depend on the budget or discount. A zero step simply leaves the table unchanged.

## Two kinds of error in one model

Write $\delta=1/D$, $p=1-\delta/(3\gamma)$, $\alpha=1-\gamma p=4/(3D)$ and $q=p(1-p)$. The empty and safe states are absorbing and pay zero and one respectively. At the risky state, both actions pay one and return to that state with probability $p$, going to empty otherwise. At each state the two actions have the same law. This is the closed part of the cited example obtained by dropping its one-action stochastic state and duplicating the deterministic actions.

The optimal values at empty, safe and risky are $0,D,v$ with $v=1/\alpha=3D/4$. We will use

$$
\frac14\le qD=\frac{p}{3\gamma}\le\frac12,\qquad
\alpha\le\frac13,\qquad \gamma p\ge\frac23.
$$

Indeed $p\ge8/9$. Every sampled update preserves the interval $[0,D]$ since $1+\gamma D=D$, and the empty state stays at zero.

At the risky state abbreviate $V_i=V_i(\mathrm{risky})$. Let $d_i$ be the first action's estimate minus the second's, $g_i=\mathbb E|d_i|$ and $m_i$ the expectation of their arithmetic mean. Write $Z_i$ for the first self-loop indicator minus the second. Given the history before round $i$, $Z_i$ has mean zero, variance $2q$ and magnitude at most one. The maximum of two numbers is their average plus half the absolute difference. Thus

$$
\begin{aligned}
d_{i+1}&=(1-\eta_i)d_i+\gamma\eta_i V_i Z_i,\\
\mathbb E V_i&=m_i+g_i/2,\\
m_{i+1}&=(1-\alpha\eta_i)m_i+\eta_i+\frac{\gamma p}{2}\eta_i g_i.
\end{aligned}
$$

For a rate coefficient $\lambda$, write $P_\lambda(a,b)=\prod_{i=a}^{b-1}(1-\lambda\eta_i)$. An empty product is one. The exact remaining deficit at safe is $D P_\delta(0,T)$. Solving the mean recurrence gives

$$
\mathbb E V_T-v=-v P_\alpha(0,T)+B_T+g_T/2,\qquad
B_T=\frac{\gamma p}{2}\sum_{i=0}^{T-1}\eta_i P_\alpha(i+1,T)g_i.
$$

All summands in $B_T$ are nonnegative. Write $K$ for the square root of the maximum statewise mean squared error. By Jensen's inequality $K\ge|\mathbb E V_T-v|$ and by the safe state $K\ge DP_\delta(0,T)$. Since $v\le D$ and $\alpha\ge\delta$, the initialization term has magnitude at most $K$. We obtain

$$
B_T\le 2K.
$$

This comparison controls cancellation between underestimation at initialization and the later bias of the maximum.

## An action gap on any sufficiently active interval

Suppose the rounds $a,\ldots,t-1$ have total step size at least one and $\mathbb E V_i\ge D/2$ throughout. Let $n=t-a$. We claim

$$
g_t\ \ge\ \frac{1}{64(1+\sqrt{n/D})}.
$$

For the proof set $h=1+\sqrt{8qn}$ and $H_a=0$. Form a stopped sum $H_{i+1}=H_i+I_i Z_i$ on this interval with $I_i=\mathbf 1_{\{|H_i|<h\}}$. Then $|H_i|\le h+1$. Conditional mean zero and conditional second moment $2q$ give $\mathbb E H_i^2\le2qn$. Hence $\Pr(I_i=0)\le1/4$ and

$$
\mathbb E[V_i I_i]\ \ge\ \mathbb E V_i-D\Pr(I_i=0)\ \ge\ D/4.
$$

We used only the bound $V_i\le D$. Both $V_i$ and $I_i$ may depend on earlier samples.

Multiplying the two recurrences and conditioning on the past gives

$$
\mathbb E[d_{i+1}H_{i+1}]=(1-\eta_i)\mathbb E[d_i H_i]
 +2\gamma q\eta_i\mathbb E[V_i I_i].
$$

Here the step sizes are deterministic. The initial cross moment is zero even when $d_a$ is random. Iterating yields

$$
(h+1)g_t\ \ge\ \mathbb E[d_t H_t]
\ \ge\ \frac{\gamma qD}{2}\left(1-\prod_{i=a}^{t-1}(1-\eta_i)\right).
$$

The last factor is at least $1-e^{-1}\ge1/2$. Together with $h+1\le2(1+\sqrt{n/D})$, $\gamma\ge3/4$ and $qD\ge1/4$ this gives the claim.

## Locating the final interval

For $0<\lambda<1$ and total step size $S$ on an interval, integration of the log derivative gives

$$
\exp\!\left(-\frac{\lambda S}{1-\lambda}\right)
\le P_\lambda\le e^{-\lambda S}.
$$

If the total step size in training is less than $4D$, the safe state alone gives $K\ge D e^{-16/3}\ge e^{-6}D^2/\sqrt T$.

Otherwise let $u$ be the latest index such that the sum of steps from $u$ through $T-1$ is at least $D$. This final interval has mass less than $D+1$. The preceding steps sum to at least $2D$. Dropping the nonnegative gap terms in the mean recurrence, for every $i\ge u$ we have

$$
\mathbb E V_i\ge v(1-P_\alpha(0,i))
\ge \frac{3D}{4}(1-e^{-8/3})\ge D/2.
$$

Also $P_\alpha(i+1,T)\ge e^{-5/2}\ge e^{-6}$ for $u\le i<T$ since $\alpha/(1-\alpha)\le 2/D$.

## Counting the step size exposed to noise

Partition this final interval into consecutive pieces of length $\ell=\lceil 8T/D\rceil$, truncating the last piece. There are at most $D/8+1$ pieces, and $\ell\le 9T/D$. Call a round small if $g_i<\beta=D/(256\sqrt T)$.

If a piece beginning at $a$ contains a small round, let $i$ be the last one. The steps from $a$ through $i-1$ must sum to less than one. Otherwise the action-gap estimate gives

$$
g_i\ge\frac{1}{64(1+\sqrt{\ell/D})}
\ge\frac{D}{256\sqrt T}
$$

since $\sqrt T\ge D$. The last small round itself contributes at most one unit of step size. Thus small rounds contribute at most two per piece. In all pieces together their total is at most $D/4+2\le3D/4$. At least $D/4$ units of step size remain where $g_i\ge\beta$. Consequently

$$
\sum_{i=u}^{T-1}\eta_i g_i
\ge \frac{D^2}{1024\sqrt T}
\ge \frac{D^2}{7168\sqrt T}.
$$

We use the weaker final inequality to match the formal counting lemma. This argument allows spikes, zeros and steps equal to one.

Finally $K\ge B_T/2\ge(e^{-6}/6)\sum_{i=u}^{T-1}\eta_i g_i$ by the product bound and $\gamma p\ge2/3$. Combining the two cases and squaring proves the stated inequality.

The result has no logarithmic denominator. It implies the bound posed for predetermined schedules since $T\ge16$. The calculation does not give a lower bound for data-dependent steps, iterate averaging or policy regret.

[Lean proof](lean/Solution.lean) · [Scope](review/scope.md) · [Prior work](review/literature.md)
