# Can many tied best arms give logarithm-free minimax regret?

**Yes.** If a learner knows that exactly $A$ of the $K$ arms are optimal, the minimax expected regret over $T$ pulls is within universal constant factors of
$$
\frac{K-A}{\sqrt{KA}}\sqrt T.
$$
This holds simultaneously for $1\le A<K\le T$. With one best arm the answer has order $\sqrt{KT}$. With one bad arm it has order $\sqrt T/K$. The latter can be much smaller than the cost of trying each arm once.

The challenge is to pay for exploration when the learner rarely encounters a bad arm. We sample a list of arm labels, keep a separate estimate for each position, and give each position a different allowance for overestimating its mean. Two bounds on the **same** policy handle the two ends of the range. The second charges estimation error only to positions whose labels are suboptimal. This retains the chance of sampling such a label even when almost every arm is optimal.

## 1. The claim and its scope

We use the [stationary model in FRL-432](../../../questions/FRL-432/v1/). For each arm $a$ there is a fixed reward law of mean $\mu_a\in[0,1]$. Each pull provides one fresh independent draw. A reward $Y$ on that arm satisfies $\mathbb E e^{u(Y-\mu_a)}\le e^{u^2/2}$ for all real $u$. Write $\mu_*=\max_a\mu_a$. Exactly $A$ arms attain $\mu_*$. The learner knows $K,A,T$ and chooses arms adaptively. The identities of the best arms, all the means and all the gaps are unknown. No positive minimum gap is assumed.

For policy $\pi$ and environment $\nu$, set $R(\pi,\nu)=\mathbb E\sum_{t=1}^T(\mu_*-\mu_{I_t})$, where $I_t$ is the physical arm pulled at round $t$. Put
$$
p=A/K,\qquad q=1-p,\qquad L=\sqrt{T/p}.
$$
Then $Tp\ge1$ and $qL$ equals the displayed rate. With absolute constants, we obtain
$$
\frac{qL}{128}\ \le\ \inf_\pi\sup_\nu R(\pi,\nu)
\ \le\ 1{,}000{,}000{,}001{,}000\, qL.
$$
The large upper constant keeps the estimates simple. The theorem concerns the scaling with $K,A,T$.

Ji, Di, Zhao, Zhao and Gu established the scale up to logarithmic factors and asked about removing those factors in [Section 7](https://arxiv.org/pdf/2609.38659v2#page=12). Some regimes were already sharp. In particular, a consequence of [Lattimore’s Theorem 2](https://arxiv.org/pdf/1511.00048#page=5) gives the required upper rate when $p\le1/2$. Ji et al. treat the case of one bad arm explicitly. The [comparison to earlier work](review/literature.md) gives the reduction and the limits of this literature search. Our main concern is a bound uniform all the way through the dense regime.

## 2. A list of positions with different penalties

Draw $T$ labels $d_0,\ldots,d_{T-1}$ uniformly and independently from the $K$ arms, with replacement. Write $m_j=\mu_{d_j}$. A label may occur repeatedly. Each position stores its own list of observed rewards, initially empty. Define
$$
r=1-p/4,\qquad z_j=\sqrt{Tp}\,r^j.
$$
A position with $n$ previous pulls has the following score, writing $z=z_j$.
$$
I_j(n)=
\begin{cases}
1-1/z & n=0,\\
\widehat m_{j,16^k}+\sqrt z/8^k-1/z & 16^k\le n<16^{k+1}.
\end{cases}
$$
Here $\widehat m_{j,b}$ averages the first $b$ observations assigned to position $j$. At each round choose the smallest position with maximum score, pull its physical label once, and append that one reward to the chosen position only. As an example, after the first observation, the estimate used in the score stays fixed through count 15. Obtaining a sixteenth observation changes both the estimate and the bonus.

This rule uses arm-specific penalties in the spirit of [unbalanced MOSS](https://arxiv.org/pdf/1511.00048#page=5). The penalty $1/z_j$ keeps late positions cheap to ignore. The bonus and the geometric update times let us bound both the cumulative cost of overestimation and a **second moment** of underestimation without taking a maximum over all arms.

Conditional on the labels, give each position a fresh independent row of $T$ potential rewards with its label's law. Using this table produces the same observed history law as pulling physical arms. For a prescribed sequence of past choices, every constraint on those choices and the corresponding observations involves only previously consumed entries. In either construction the next chosen position depends measurably on those entries and the next unused draw has the law of its physical label. Integrating this kernel and summing over the finitely many choice sequences proves the assertion by induction, also for continuous laws. In particular two positions that share a label consume separate draws. This is the first of the two model identifications in the [scope note](review/scope.md).

## 3. Two bounds for one position

Fix a position of mean $m$ and parameter $z>0$. Suppress its index. For $k=0,\ldots,T-1$, let $a=2^k$, $s=\sqrt z$ and set
$$
X_k=a^2(\widehat m_{a^4}-m),\qquad O_k=X_k/a^2+s/a^3.
$$
For $a^4>T$ set $X_k=0$ instead. These extra scales can only add nonnegative terms to our bounds. At a real scale $O_k$ is the difference between the index before the penalty and the mean. Define
$$
V_k=(O_k-1/(2z))_+,\qquad U_k=(-O_k)_+,
$$
$$
P=2z+16\sum_k a^4V_k,\qquad D=z^{-2}+\sum_k U_k^2.
$$
All quantities use the full potential reward row for analysis. The learner only sees observed prefixes. We claim
$$
\mathbb E P\le 10^9 z,\qquad \mathbb E D\le10^9/z^2. \tag{1}
$$

First consider how the two random variables control a run. At count $n$, charge the position
$$
c(n)=(I(n)-m+1/(2z))_+
$$
whenever it is selected. At $n=0$ the charge is at most $(1-1/(2z))_+\le2z$. At a positive count in block $k$ it is $V_k$. There are at most $16a^4$ such counts in that block, and selection increments the count. Hence total charges are at most $P$ on every trajectory. At every count the squared positive shortfall $(m-I(n))_+^2$ is at most $2D$. This follows at zero from $m\le1$ and otherwise from $m-I(n)\le1/z+U_k$.

To prove (1), put $\Phi(x)=e^x+e^{-x}$. Independence within a row and the moment assumption give $\mathbb E\Phi(X_k)\le 2e^{1/2}\le6$ because the $a^4$ centered observations have coefficients $1/a^2$. The same bound holds for the padding. We use $|x|^b\le b!\Phi(x)$ for nonnegative integers $b$.

For $x=X_k$, the following envelopes hold.
$$
a^4 V_k\le10^6\Phi(x)
\begin{cases}
sa & a\le s,\\
z^2/a^2 & a>s,
\end{cases}
\qquad
U_k^2\le10^6\Phi(x)
\begin{cases}
a^2/z^3 & a\le s,\\
1/a^4 & a>s.
\end{cases}
$$
Indeed, if $a\le s$, then $a^4 V_k\le sa(|x|+1)$. If $s<a\le2s$, then $a^4V_k\le a^2(|x|+1)$ and $a^2\le16z^2/a^2$. For $a>2s$, a positive $V_k$ requires $x/a^2>1/(4z)$, so $a^4 V_k\le a^2x\le16z^2x^3/a^2$. For the shortfall, $U_k^2\le x^2/a^4$ always. When $a\le s$ and $U_k>0$, we have $|x|\ge s/a$, giving $x^2/a^4\le a^2|x|^8/z^3$. The factorial inequality through degree eight suffices.

As $a$ doubles, the weights of the first envelope grow by two up to at most $z$ and then decrease by four starting at most at $z$. Those in the second grow by four up to at most $z^{-2}$ and then decrease by sixteen starting at most at $z^{-2}$. The two sums are at most $10z$ and $10/z^2$ even if one range is empty. Taking expectations proves (1), since $2+16\cdot6\cdot10^6\cdot10<10^9$. This calculation uses no independence between the scales.

## 4. Two comparisons to one optimal position

Fix a label tuple $d$ that contains an optimal position $i$. Write $R(d)$ for conditional expected regret and $Z=\sum_{j:m_j<\mu_*} z_j$. Let $B=(\mu_*-I_i)_+$ at the current round. If the selected position $j$ is suboptimal, maximization of the index gives
$$
\mu_*-m_j \le c_j+B-\frac1{2z_j}.
$$
For any $z>0$, squaring $zB-1$ gives $B\le1/(2z)+zB^2/2$. As $B^2\le2D_i$, the gap is bounded both by $c_j+1/z_i+z_iD_i$ and by $c_j+z_jD_i$. Optimal pulls contribute zero. Summing before taking expectations and using (1) yields, with $C=10^9+1$,
$$
R(d)\le C(Z+T/z_i),\qquad
R(d)\le C(1+T/z_i^2)Z. \tag{2}
$$
The learner need never have sampled position $i$ to use it as a competitor. The second inequality gives zero when every sampled label is optimal. This is the feature needed for dense sets of good arms.

## 5. Averaging the random list

We have $\sum_j z_j\le4L$, hence $\mathbb E Z\le4qL$. When present, the first optimal position $J$ has unnormalized probabilities $\Pr(J=j)=pq^j$ for $j<T$. A list with no optimal label has probability $q^T$ and contributes at most $Tq^T\le q/p\le qL$, by comparison with the geometric series and $Tp\ge1$. All expectations involving $J$ below include only lists with a hit.

If $p\le1/2$, use the first bound of (2). Since $T/z_J=Lr^{-J}$,
$$
\sum_{j=0}^{T-1}p q^j r^{-j}\le\frac{p}{1-q/r}=\frac{4r}{3}\le2.
$$
The cost of this term is at most $2CL\le4CqL$ and the term in $Z$ costs at most $4CqL$.

If $p>1/2$, use the second bound of (2). For $J=0$ it gives a contribution at most $3C\mathbb E Z$. For $1\le J<T$ we may use $Z\le4L$ since the event already requires a bad first label. The term $C Z$ contributes at most $4CqL$ on this event. For the remaining term, $T/z_J^2=p^{-1}r^{-2J}$ and
$$
\sum_{j=1}^{T-1}p q^j r^{-2j}
\le\frac{p q}{r^2-q}\le2q,
\qquad r^2-q=p/2+p^2/16.
$$
Its contribution is at most $16CqL$. These bounds also account for the dependence between $J$ and $Z$. Including the missed lists gives the claimed upper bound with the conservative multiplier $1000C$.

## 6. Lower bound with a small fraction of bad arms

Use Bernoulli rewards. Their centered values lie in $[-1,1]$ and have mean zero, so convexity gives the required exponential moment bound via $\cosh u\le e^{u^2/2}$. Fix any policy for the known parameters. Let $Q$ be its history law when every arm is fair. For a set $S$, let $P$ be its history law after shifting the means in $S$ by $\delta$, with $|\delta|\le1/4$. For any set $C'$ let $N_{C'}$ be its pull count.

A randomized algorithm can use an independent private seed for all its random decisions. For a binary history $h$ let $E_h$ be the set of seeds that issue its prescribed actions when fed its recorded rewards. The probability of that history with seed in a measurable set $F$ is
$$
\lambda(F\cap E_h)\prod_{(a,b)\ \mathrm{in}\ h}
\mu_a^b(1-\mu_a)^{1-b},
$$
where $\lambda$ is the seed law and the product counts repetitions. Thus its next-action kernel is the same for all interior Bernoulli means. It is the fraction of compatible seeds choosing each next action. At histories with zero seed mass take an arbitrary common kernel. This second model identification justifies using one finite history strategy under all alternatives, including the all-fair reference. The latter serves only for comparison and need not have exactly $A$ best arms.

Let $W=dP/dQ$. The action factors cancel in the likelihood ratio. Each pull in $S$ contributes $-\tfrac12\log(1-4\delta^2)\le4\delta^2$ to the conditional expected negative log likelihood ratio under $Q$. Other pulls contribute zero. Consequently
$$
\mathbb E_Q (1-\sqrt W)^2 \le \mathbb E_Q[-\log W]\le4\delta^2\mathbb E_Q N_S,
$$
where the first inequality follows from $\log y\le y-1$ at $y=\sqrt W$ and $\mathbb E_Q W=1$. Multiply $1\le2W+2(1-\sqrt W)^2$ by $N_{C'}\le T$ and integrate to obtain
$$
\mathbb E_Q N_{C'}\le2\mathbb E_P N_{C'}+8T\delta^2\mathbb E_Q N_S. \tag{3}
$$
Using the count in this inequality matters when very few arms are bad.

Average the fair-world counts over all sets of size $A$ to obtain a set $G$ with $\mathbb E_Q N_G\le Tp$. Write $B=G^c$, so $\mathbb E_Q N_B\ge Tq$.

**At most half optimal.** Raise $G$ by $\delta=L/(16T)\le1/16$. Now $G$ is exactly the best set. With $S=G$ and $C'=B$, the last term of (3) is at most $T/32$. Since $q\ge1/2$, we get $\mathbb E_P N_B\ge T/8$. Regret is at least $L/128\ge qL/128$.

**More than half optimal.** Lower $B$ by $1/(16\sqrt T)$, leaving $G$ optimal. In (3) take $S=C'=B$. The last term is $\mathbb E_Q N_B/32$, so $\mathbb E_P N_B\ge Tq/4$. Regret is at least $q\sqrt T/64\ge qL/128$. Lowering the bad arms follows the dense family of [Ji et al., Appendix B.2](https://arxiv.org/pdf/2609.38659v2#page=17). The count-weighted comparison avoids a logarithmic loss.

Each policy therefore faces a valid instance with the stated lower regret. This proves both sides for the archived model. The [Lean file](lean/Solution.lean) checks the two finite representations of the upper and lower arguments. The identifications with a physical learner in Sections 2 and 6 are written arguments. Adaptation to an unknown number of optimal arms and high-probability regret remain separate questions.
