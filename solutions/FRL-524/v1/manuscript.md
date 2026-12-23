# How expensive is an almost unused anchor?

No. In the [archived empirical-norm inequality](../../../questions/FRL-524/v1), every valid multiplier satisfies
$$
\liminf_{H\to\infty}\frac{\log g(H)}{H}\ge\frac12.
$$
Conversely $g(H)=e^{H/2}$ suffices. This identifies the optimal exponential rate for this normalization. It does not assert optimal polynomial factors.

## Lower bound

Fix $m\ge1$, $H=m+12$, $n=\lceil e^m\rceil$, $\gamma=1$, $d=H$, two actions and $\delta=1/4$. Start live. In the live state, going stays live and anchoring enters a dead state. The dead state is absorbing. The feature is $e_1$ for going while live and zero everywhere else. Rewards vanish except for going while live. That action pays $b\in\{0,1\}$ at stage one, then one at every later stage. The two worlds have identical transition kernels. The learner may even know these kernels.

Let $\sigma(q)=e^q/(1+e^q)$ and $v_0=0$. In the common suffix of length $j+1$, the live go value and the behavior value are
$$
q_{j+1}=1+v_j,\qquad v_{j+1}=\sigma(q_{j+1})q_{j+1}.
$$
The first go value is $b+v_{H-1}$. The anchor value is zero even with the continuation included. Dead-state values vanish. Reward and value coefficients are the respective scalars times $e_1$. All bounds follow from $0\le v_j\le j$. Supply the **same** parameter class in both worlds, containing zero, $e_1$, every $q_j e_1$ in the suffix, and both possible first-stage coefficients. It has at most $H+3$ elements, so $\log N(\Theta,\|\cdot\|_\infty,1/n')\le 2d\log n'$ for every integer $n'\ge2$. Zero padding keeps the class common across stages. The question assumes linear rewards and values. The transition kernel itself need not be linear.

### The suffix loses at most six units

The one-step loss $q/(1+e^q)$ is at most $1/2$ for $q\ge0$ since $e^q\ge(1+q/2)^2\ge2q$. Thus $j/2\le v_j\le j$. At step $i$, $i/2\le q_i\le i$, so the loss is at most $i e^{-i/2}\le i(2/3)^i$. Summing gives
$$
v_j\ge j-6+(2j+6)(2/3)^j\ge j-6 .
$$

### The common observation

Let $E$ be the event that every trajectory goes at the first decision. In either world $q=b+v_{H-1}\ge m+5$, so
$$
P_b(E)=\sigma(q)^n\ge1-\frac n{1+e^q}\ge1-2e^{-5}>\frac34 .
$$
Conditionally on $E$, **all** observed states and actions have the same joint law in both worlds. They start the suffix live and use identical continuation rules. No reward is observed. Thus an arbitrary randomized estimator has one common conditional output law $\mu$ for the first go reward.

On $E$ the first empirical design is $n e_1 e_1^\top$, so the claimed radius there is
$$
R=C\frac{\sqrt H+4H^2g(H)\sqrt{\log(4nH)}}{\sqrt{n+1}}.
$$
If $R<1/2$, the two permissible closed intervals centered at zero and one are disjoint. One has $\mu$-mass at most $1/2$. That world has unconditional failure probability at least $3/8$, exceeding $\delta$. The simultaneous claim in particular requires success on this coordinate.

Consequently $R\ge1/2$. Using $\sqrt{\log(4nH)}\le2H$ and $n\ge e^m$ yields
$$
e^{m/2}\le18 C H^3(1+g(H)).
$$
This holds for every integer $H\ge13$ under a uniform guarantee. The right-hand constraint forces $g(H)\to\infty$ and the displayed lower exponent follows by taking logarithms.

## Matching upper bound

Put $K=|A|$, $L=\log(nH/\delta)$ and take an infinity-norm parameter net at radius $1/n$. Representatives may instead be in-class points at twice the radius. Its size $M$ satisfies $\log M\le c d\log n$. At each stage convert the linear scores to values by clipping to $[0,H]$. Scores at the anchor remain zero. Pick a net model of maximum conditional action likelihood given that stage's states, with fixed deterministic tie breaking. The construction is statistical and need not be computationally efficient.

### Fit in square-root coordinates

Fix a stage and condition only on its $n$ observed states. The actions are independent with conditional laws $p_i$ by independence of trajectories. For any fixed candidate laws $q_i$ put
$$
D_i^2=\sum_a(\sqrt{p_i(a)}-\sqrt{q_i(a)})^2,\qquad
B=\prod_i q_i(a_i)/p_i(a_i).
$$
The conditional expectation of $\sqrt B$ is $\prod_i(1-D_i^2/2)\le\exp(-\sum_i D_i^2/2)$. By Markov's inequality and a union bound over net points and stages, with probability at least $1-\delta/2$ every candidate satisfies
$$
\tfrac12\log B+\tfrac12\sum_iD_i^2\le\log(2MH/\delta).
$$
A nearest representative to the true score parameter differs by at most $2\sqrt d/n$ in every clipped score. Log-sum-exp is 1-Lipschitz in the supremum norm by termwise comparison of exponentials. The representative therefore loses at most $4\sqrt d$ in total log likelihood, and so does the selected candidate. For that candidate, $\sum_i D_i^2\le2\log(2MH/\delta)+4\sqrt d\le C_c d L$, where constants with subscript $c$ depend only on the fixed entropy constant.

### Recover anchored scores and behavior values

Every action probability in either model is at least $e^{-H}/K$. As a function of the square-root probability, the logarithm has derivative bounded by $\sqrt K e^{H/2}$ on this square-root range. Since each score equals its log probability minus the anchor log probability, the maximum absolute score error at state $i$ is at most $4\sqrt K e^{H/2}D_i$. Also $\|p_i-q_i\|_1\le2D_i$ by Cauchy–Schwarz. For $\widehat V_i=\sum_a q_i(a)\widehat Q_i(a)$ the value error is at most $(4\sqrt K e^{H/2}+2H)D_i$.

### Regress the reward

At a fixed stage let $X$ have the sampled feature rows, $B_X=I+X^\top X$ and $y_i=\widehat Q_h(s_i,a_i)-\gamma\widehat V_{h+1}(s_i')$, with terminal value zero. Use $\widehat w=B_X^{-1}X^\top y$ and predict $\phi^\top\widehat w$. Write
$$
y-Xw=e+\gamma\xi,\qquad
\xi_i=(P_hV_{h+1})(s_i,a_i)-V_{h+1}(s_i').
$$
By the preceding simultaneous bounds the vector of estimation errors has
$$
\|e\|_2\le (1+\gamma)(4\sqrt K e^{H/2}+2H)\sqrt{C_c dL}.
$$
The next-stage value bound applies at the same sampled next states. No conditional independence of those fitted values is used.

The matrix $B_X^{-1/2}X^\top$ has operator norm at most one, since its product with its transpose is $I-B_X^{-1}$. Conditional on the current stage's state-action sample, the true innovations $\xi_i$ are independent, centered and lie in intervals of length at most $H$. Hoeffding's inequality for each row of this matrix and a union bound over $dH$ rows give
$$
\|B_X^{-1/2}X^\top\xi\|_2\le H\sqrt{d\log(4dH/\delta)/2}
$$
simultaneously with probability at least $1-\delta/2$. At the final stage take $\xi=0$. This is a separate high-probability event. There is no conditioning on the fitted models.

Finally
$$
|\phi^\top(\widehat w-w)|\le\|\phi\|_{B_X^{-1}}
\big(\sqrt d+\|e\|_2+\gamma\|B_X^{-1/2}X^\top\xi\|_2\big).
$$
Here $\sqrt d$ bounds the ridge bias. Since $n\ge2$ and $d,K,H\ge1$, $\log(4dH/\delta)\le C' d L$. Enlarging the constant gives the required bracket $\sqrt d+(1+\gamma) K d H e^{H/2}\sqrt L$ up to one common factor. The event controls all query features at once.

The cost comes from the rare reference action required to calibrate a log odds ratio. Many observations along a feature direction do not by themselves make that calibration accurate.

## How much of the calendar horizon matters?

A refinement for known discount $\gamma$ replaces $H$ by
$$
B=B_H,\qquad B_0=0,\quad B_{j+1}=1+\gamma B_j
$$
in **both** factors $H e^{H/2}$ on the upper side, leaving the logarithm unchanged. The true scores and values at a stage with $j$ decisions left lie in $[0,B_j]$ by induction. Clip to this interval when fitting. Use $B$ for the score range in the logarithm and value calculation, and for the length of the innovation intervals. The number of stages in the unions stays $H$. This proves the stated refinement.

The corresponding two-state obstruction also depends on $B$. Define $v_0=0$, $q_{j+1}=1+\gamma v_j$, $v_{j+1}=\sigma(q_{j+1})q_{j+1}$ for the common suffix. Then
$$
B_j/2\le v_j\le B_j,\qquad B_j-v_j\le F(B_j),\quad F(x)=4(1-e^{-x/4}).
$$
Indeed the first pair follows by induction since a nonnegative score loses at most $1/2$. The next loss is at most $q_{j+1}e^{-q_{j+1}}\le e^{-q_{j+1}/2}\le e^{-B_{j+1}/4}$, since $q\le(1+q/4)^2\le e^{q/2}$. Concavity gives $\gamma F(x)\le F(\gamma x)$ and the derivative gives $F(x+1)-F(x)\ge e^{-(x+1)/4}$. Together these prove the induction for $F$.

In particular $b+\gamma v_{H-1}\ge B-5$. For $B\ge11$ take $n=\lceil e^{B-10}\rceil$. The previous common event again has probability at least $3/4$. With $d=H$ the same radius inequality yields
$$
e^{(B-10)/2}\le18 C H^3(1+g(H,\gamma)).
$$
The bounds identify the exponent $1/2$ relative to $B$ along any sequence with $\log H=o(B)$, if multipliers may use the known discount. For fixed discount below one the upper exponential factor is bounded. No exponential necessity is inferred in the regime $B=O(\log H)$ under a normalization that already pays polynomial factors in $H$.

## Covering conventions

[Assumption 3.4](https://arxiv.org/pdf/2305.18438v3#page=6) prints a covering condition for all positive sample sizes. The archived question starts at two. Even if a one-ball cover at radius one is required at integer sample size one, the obstruction persists. Set $d=H^2$ and replace $e_1$ by the unit vector $u=\mathbf1/H$. Use the same scalars as before and add $(H/2)u$ to the common class. All coefficients lie within infinity-norm distance at most $1/2$ of that center. For $n'\ge2$ there are at most $H+4$ points and the same entropy constant works. The design on $E$ is $n uu^\top$, the reward coefficient bound still holds, and the right-hand polynomial in the finite lower inequality increases from $H^3$ to at most $H^4$. Its exponential rate is unchanged.

If the auxiliary linear transition model were imposed on **every** action via the very same zero anchor feature, the anchor transition row would have mass zero. This explains the importance of retaining the estimation assumptions actually used by the question.
