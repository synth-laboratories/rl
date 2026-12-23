# Finite records for regenerative variance estimation

## Result

[Agrawal, Prashanth and Maguluri, v2, §6, fourth direction](https://arxiv.org/pdf/2409.05733v2#page=25) ask about the finite-sample mean squared error of estimators based on visits to a regeneration state. Here we use a single record of fixed length, discard both incomplete cycles and estimate the mean from the same complete cycles. A return time controls the answer. We also show that the exponent of that time in the bound cannot be improved in general.

Let $P$ be a finite irreducible aperiodic Markov kernel with stationary distribution $\pi$. Fix $|f|\le1$, a state $s$ and an initial state. Given $X_0,\ldots,X_n$ and $f(X_i)$ for $i<n$, estimate
$$
\kappa=\lim_{m\to\infty} m^{-1}\operatorname{Var}_\pi\left(\sum_{i=0}^{m-1}f(X_i)\right).
$$
Put $H=\max_x E_x\tau^+$ where $\tau^+=\inf\{t\ge1:X_t=s\}$. This includes a **return** when $x=s$. Let $T_0$ be the first visit at a nonnegative time and $T_j$ the successive returns. Define $L_j=T_j-T_{j-1}$ and $Y_j=\sum_{i=T_{j-1}}^{T_j-1} f(X_i)$. In the estimator all sums run over $j\ge1$ with $T_j\le n$. Write $W=\sum L_j$ and
$$
\widehat\mu=\frac{\sum Y_j}{W},\qquad
\widehat\kappa=\frac{\sum(Y_j-\widehat\mu L_j)^2}{W}.
$$
Return zero if $W=0$. This estimator needs no chain parameters.

**Theorem.** For every $n\ge1$,
$$
E(\widehat\kappa-\kappa)^2\ \le\ 2^{19}H^2\min(1,H/n).
$$
Conversely, for each $h\ge2$ the worst-case MSE of any estimator on two states with $H\le h$ is at least
$$
\frac{h^2}{54}\min(1,h/n).
$$
The upper bound is nondecreasing in $H$. Replacing $H$ by $h$ and using the lower bound gives both minimax comparisons in the question. The constants need not be optimal. All state spaces and all starting points share the same guarantee.

## Cycle identities

The strong Markov property gives independent cycles with common law $(L,Y)$ even when the initial segment starts elsewhere. Put $m=EL$, $\mu=\pi f$, $D=Y-\mu L$. Then $ED=0$ and $ED^2=m\kappa$.

Here is a proof of both identities. The vector of expected visit counts in a cycle is invariant under $P$, since replacing each visit by the next one replaces just the starting $s$ by the ending $s$ in the sum. Its total mass is $m$, so it equals $m\pi$. This proves the mean identity. Solve $(I-P)V=f-\mu$ on the finite space. Existence follows since the kernel of $I-P$ consists of constants by irreducibility and the range therefore consists of stationary-mean-zero vectors. The martingale differences $V(X_{i+1})-PV(X_i)$ telescope to the centered sum up to a bounded endpoint term. Stationary second moments divided by time thus give $\kappa=\pi(PV^2-(PV)^2)$, by orthogonality and Cauchy–Schwarz. The endpoint term on the cycle is zero. The differences stopped at $L$ are still orthogonal, with summable second moments since $V$ is bounded and $EL<\infty$. Their sum is $D$, with second moment equal to the expected sum of conditional variances on the cycle. The visit-count identity gives $m\kappa$.

For every integer $k\ge1$ we have
$$
E_x[(\tau^+)^k]\le k! H^{k-1} E_x\tau^+,\qquad E[L^k]\le k!m H^{k-1}.
$$
For $k>1$, telescope $l^k$ to bound it by $k\sum_{i=0}^{l-1}(l-i)^{k-1}$. Conditional on the history at $i$ with $\tau^+>i$, the residual wait has the law from $X_i$, so induction bounds its $(k-1)$st moment by $(k-1)!H^{k-1}$. The sum of survival probabilities is the mean. Finiteness of the mean follows from a uniformly positive probability to hit $s$ within one fixed block on a finite irreducible chain. Thus $\rho=EL^2/m\le 2H$ and $\kappa\le4\rho\le8H$.

## One extra cycle in the analysis

Let $C=C(L,Y)$ have mean zero and finite second moment. For $S_C=\sum_{T_j\le n} C_j$, summing only complete cycles as before, we claim
$$
E S_C^2 \ \le\ 4(n+H) E C^2/m.
$$
Extend the chain for analysis. Include every cycle whose starting visit is at or before $n$. There are at most $n+1$ such cycles, and zero if $T_0>n$. For each cycle this inclusion is determined before its draw, so the second moment of the enlarged sum equals its expected count times $EC^2$ by orthogonality. That product also equals the expected sum of its squared terms. The total length of the enlarged sample has expectation equal to the expected count times $m$, by the same conditioning. The length is bounded by $n$ plus the time from $n$ to the next strictly later visit, so the expected count is at most $(n+H)/m$. The removed term, if any, has squared magnitude bounded by the sum of squares. Apply $(a-b)^2\le 2a^2+2b^2$. This argument avoids treating the last complete cycle as a stopping time.

## Error of the mean estimated from the same log

Take the three centered quantities
$$
C_1=D,\quad C_2=D^2-\kappa L,\quad C_3=L^2-\rho L.
$$
Their second moments are bounded respectively by $8mH$, $512mH^3$ and $32mH^3$. Indeed $|D|\le2L$ and $(a-b)^2\le a^2+b^2$ for $a,b\ge0$. Apply the second and fourth moment inequalities above. Write $S_i=S_{C_i}$. For $n\ge H$ their $L^2$ norms are bounded by $8\sqrt{nH}$, $64\sqrt{nH^3}$ and $16\sqrt{nH^3}$.

On $W\ge n/2$ put $\delta=\widehat\mu-\mu=S_1/W$. Both centered cycle rewards have magnitude at most twice the cycle length, so
$$
\begin{aligned}
W|\widehat\kappa-\kappa|
&\le |S_2|+4|\delta|\sum L_j^2\\
&\le |S_2|+8|S_3|+8H|S_1|.
\end{aligned}
$$
The second line uses $|\delta|\le2$ on the fluctuation $S_3$ and the exact identity $\delta W=S_1$ on the remaining $\rho W$. By the triangle inequality the squared error integrated over this event is at most $512^2 H^3/n$.

If there is a visit in $[0,n/4]$ and another in $[3n/4,n]$, we have $W\ge n/2$. The first failure requires a wait exceeding $n/4$. For the second failure use the strictly positive wait from $\lceil3n/4\rceil-1$. The remaining number of transitions is at least $n/4$. Each failure probability is at most $6H^3(4/n)^3$ by the third moment inequality. Since $0\le\widehat\kappa\le4n$ and $0\le\kappa\le8H$, the error for $n\ge H$ is at most $8n$. The bad event contributes at most $64\cdot768 H^3/n$. For $n<H$ the deterministic error is at most $8H$. These constants prove the upper bound.

## An experiment that costs this many transitions

On $\{-1,1\}$ stay put or flip the sign with probability $q$ of flipping. Fix the same initial state in both experiments, reward $f(x)=x$ and return state $1$. Then $H=\max(2,1/q)$ and $\kappa=(1-q)/q$, by summing the stationary covariances $(1-2q)^j$. Take the two flip probabilities
$$
q_0=1/h,\qquad q_1=(1+\delta)/h,\qquad
\delta=\tfrac12\sqrt{\min(1,h/n)}.
$$
Both chains satisfy $H\le h$ and $q_1\le3/4$. The record is equivalent to $n$ independent Bernoulli flip indicators. Let $P_i$ denote their law and $Z=dP_1/dP_0$. A single factor of $Z$ equals $1+\delta$ on a flip and $1-\delta/(h-1)$ otherwise. Hence
$$
E_0 Z^2=(1+\delta^2/(h-1))^n\le2.
$$
Indeed $n\delta^2/(h-1)\le 1/2$ and $(1+x)^n(1-nx)\le 1$ by induction for $x\ge0$. For an estimate $F$, write $u,v$ for the respective targets, $R_0,R_1$ for the two mean squared errors. The gap $u-v=h\delta/(1+\delta)$ is at least $(h/3)\sqrt{\min(1,h/n)}$. On the other hand
$$
u-v=E_0[Z(u-F)]+E_1[F-v]\le\sqrt{2R_0}+\sqrt{R_1}.
$$
Cauchy–Schwarz gives $(u-v)^2\le 3(R_0+R_1)$. Thus the worse risk is at least $h^2\min(1,h/n)/54$. The argument includes a common independent random seed for the estimator.

## Finite formulation for checking the bound

The verification uses a finite law of cycles. This is an exact reduction for each fixed $n$. Retain distinct pairs $(L,Y)$ with $L\le n$. Replace the tail $L>n$, if present, by one outcome carrying the conditional means of $L,Y,C_1,C_2,C_3$ there. This outcome never completes. Its centered quantities need only agree with the defining polynomials on the outcomes that can complete. Conditional averaging preserves the means and decreases second moments. Compress $T_0>n$ in the same way. Each retained atom keeps its probability. The tail atom takes the whole tail probability. Null events are omitted. The retained law is finite since the chain is finite and $n$ is fixed. At $T_0$ the state is always $s$. The subsequent cycles are therefore independent of this delay and independent of each other. Compress these draws separately. Taking $n+1$ potential cycles suffices since every cycle consumes at least one transition. For the delay use $T_0\le\tau^+$ and conditional Jensen to preserve its third-moment bound.

For any real $0\le u\le n$, conditional on $L>u$, the residual $L-u$ has first and third moments bounded respectively by $H$ and $6H^3$ whenever the conditioning event has positive probability. Apply the Markov property at $\lfloor u\rfloor$ and the bounds already proved. Compression preserves the event and Jensen's inequality preserves both bounds. These are the residual assumptions used in the finite proof. The first bounds the expected extended span recursively by considering the first cycle. The third controls the probability of missing the last quarter. With remaining budget $r>n/4$ a cycle exceeding $r-n/4$ fails to reach the final window exactly if it exceeds $r$. Conditional on exceeding $r-n/4$, this happens with probability at most $6H^3(4/n)^3$. Shorter cycles simply restart the same calculation with smaller budget.

The Lean result proves the complete-record upper bound given these cycle hypotheses and a two-record lower bound for arbitrary estimates of the Bernoulli experiment. The Markov-chain reduction, Poisson equation and cycle moment derivations above are mathematical arguments in the paper.
