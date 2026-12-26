# When a shared policy stops seeing a solvable prompt

Every prompt can have a correct answer, every correct answer can start with positive probability, and one parameter vector can make **all** success probabilities arbitrarily close to one. Even then, a finite-group learner can permanently miss one of the prompts. We give a test from the shared features, an asymptotic formula for rescuing a rare prompt, and an optimal control rule when there really is a tradeoff.

These are scoped answers to [FRL-827](../../../questions/FRL-827/v1/). Write $p_i$ for success on prompt $i$ and $\mu_i>0$ for its probability, with $\sum_i\mu_i=1$. Define
$$
P_k(p)=1-\sum_i\mu_i(1-p_i)^k,\qquad R=P_1.
$$
Repeated test samples are independent **conditional on the trained policy**. For a random trained policy we take the expectation of this score without first averaging the policies. At one prompt every deterministic increase in $p_i$ improves every finite $k$. An inversion can concern a mixture of prompts or of training outcomes.

* Sections 1–4 give a necessary and sufficient test for almost-sure joint success in a class of linear shared policies. Another test identifies exactly which sets can be solved while the other prompts receive only finitely many informative updates. The alternatives exhaust the sample space up to a null set for any finite number of prompts.
* Sections 5–6 quantify inversion. With initial rare log odds $-L$ and interference above threshold, the log probability of eventual joint success is asymptotic to $-L^2/[2(b+c)s_1]$, where $s_1=\eta\sqrt{G-1}/G$ for exact whitening and $b,c$ come from the shared features. The time to lose coverage has a different scale.
* Sections 7–9 give a finite-horizon optimal entropy process under a group update cap, a minimax tradeoff against a choice of test budget, and a counterexample to using per-prompt floors as the aggregate frontier.
* Sections 10–12 treat the entropy law and support expansion. An exact exponential law fails even locally on finite affine softmax rays. A scaling model gives a regime where it is accurate. A prompt with zero initial mass can be activated in some architectures, and we give exact tests for when that happens.

## 1. From a group to a random walk

Each prompt has a binary choice with log odds
$$
X_i=x_i+u_i^\top\theta,\qquad p_i=\sigma(X_i)=1/(1+e^{-X_i})
$$
for the correct token. The $u_i$ are shared-parameter features. This includes a shared final layer over fixed hidden states with either choice allowed to be the correct one. Start at $\theta=0$. At each time draw one iid prompt and $G\ge2$ conditionally iid responses. Use the average of score times group-standardized reward with the population denominator, zero on a constant group. The step $\eta>0$ and group size are fixed within a run. This is a single refreshed pass with no KL term, so strictly positive clip widths are inactive. If exactly $j$ responses are correct, the increment is
$$
\Delta\theta=s_j u_i,\qquad s_j=\eta\sqrt{j(G-j)}/G .
\tag{1}
$$
Indeed the centered successes sum to zero across the group, so the $-p_i$ part of the score cancels and the remaining empirical covariance divided by the spread is the spread itself. Both endpoints $s_0,s_G$ vanish. A mixed group is called a move. Its conditional probability given the prompt is
$$
h_G(X)=1-\sigma(X)^G-\sigma(-X)^G.
$$
With absolute constants $0<c_1<c_2$,
$$
c_1\min(1,G e^{-|X|})\le h_G(X)\le c_2\min(1,G e^{-|X|}).
\tag{2}
$$
Use a union bound for the upper bound. For the lower one, ask that the first draw be the majority token and some remaining draw the minority. The minority probability is between $e^{-|X|}/2$ and $e^{-|X|}$.

Let $K_{ij}=u_i^\top u_j$, $U_i$ the sum of the step multipliers on prompt $i$. Thus $X=x+KU$. In §§2–4 one may use any fixed positive multipliers on mixed groups. This includes fixed additive smoothing in the spread and a positive cap on the group multiplier. The prompt sampling and move test stay the same.

Assume $K$ is symmetric positive definite with $K_{ij}\le0$ for $i\ne j$. For a nonempty subset $S$ define
$$
r^S=K_{SS}^{-1}\mathbf1,\qquad D_i(S)=-K_{iS}r^S\quad(i\notin S),
$$
and put $D_i(\varnothing)=0$. Principal inverses are entrywise nonnegative. Indeed if $Kv\ge0$, multiplying by the nonnegative negative part of $v$ gives a contradiction to positive definiteness unless that part vanishes. Apply the same proof to a principal matrix. All entries of $r^S$ are strictly positive by its defining equation. Enlarging $S$ weakly increases its old entries of $r^S$ by the same inverse argument, so $D_i(S)$ is nondecreasing under inclusion. Joint solvability follows by taking $\theta=t\sum_j r_j^{\rm all}u_j$ and increasing $t$.

## 2. Interference threshold

**Theorem 1.** Fix arbitrary finite initial margins and positive prompt probabilities.

1. All prompts converge to success probability one almost surely if and only if
$$
D_i(\text{all except }i)\le 1\quad\text{for every }i.
\tag{3}
$$
In that case $X_i(n)/\log n\to1$ and $U_i(n)/\log n\to r_i^{\rm all}$ almost surely, where $n$ counts all groups.
2. For any nonempty $S$, the event that all prompts in $S$ converge to success probability one while each other prompt makes only finitely many moves has positive probability if and only if
$$
D_i(S)>1\quad\text{for every }i\notin S .
\tag{4}
$$
On that event $X_i(n)/\log n\to1$ on $S$ and $X_i(n)/\log n\to-D_i(S)$ outside, almost surely. Joint success always has positive probability.
3. Almost surely **one of the outcomes in part 2 occurs**. Each prompt either makes infinitely many moves and reaches success probability one, or makes finitely many moves and its success probability tends to zero.

For example, take orthogonal unit features for $m$ common prompts and a rare prompt with feature $-\sum_j b_j u_j+\sqrt d\,u_\perp$, $b_j\ge0$, with $u_\perp$ a new unit direction and $d>0$. The rare prompt's coefficient is $\sum b_j$. Each common prompt's coefficient is
$$
\frac{b_j(1+\sum_{\ell\ne j} b_\ell)}{d+b_j^2}.
$$
This follows by eliminating the other common coordinates in the linear system. For sufficiently large $d$ only the rare prompt can fail. Many weak effects can cross the threshold even when each individual interference is small.

### Why the signs eventually settle

A low-probability move can change several margins at once. In particular it is not enough to say that every mixed group improves its own prompt. The following bounded potential controls all such interactions, with **no small-step hypothesis**.

Put $w=K^{-1}\mathbf1$, $z_i=e^{-|X_i|}$, and let $m_j$ be the conditional expected increment in $U_j$ per draw, including selection of the prompt. Then
$$
l z_j\le m_j\le M_0 z_j
$$
for fixed $0<l\le M_0$. For example one may take $l=(\min_i\mu_i)(\min s_j)/2$ and $M_0=G(\max_i\mu_i)(\max s_j)$, with extrema over mixed counts. Two initial samples disagree with probability $2z/(1+z)^2\ge z/2$. Write $B$ for a bound on the absolute jump of any margin in one draw, $A=\max_j w_j K_{jj}$ and $q$ for the number of prompts. For $\delta>0$ take
$$
F(X)=\sum_i w_i\int_{X_i}^{\infty}e^{-\delta|t|}\,dt .
$$
It lies between zero and $2\sum_i w_i/\delta$. The integrand along a jump is between $e^{-\delta B}z_i^\delta$ and $e^{\delta B}z_i^\delta$. Consequently the conditional drift is at most
$$
-e^{-\delta B}\sum_j w_jK_{jj}m_j z_j^\delta+
e^{\delta B}\sum_j\sum_{i\ne j}w_i(-K_{ij})m_j z_i^\delta .
$$
By symmetry the sum of the off-diagonal coefficients in column $j$ is $w_j K_{jj}-1$. For the excess from replacing $z_i^\delta$ by $z_j^\delta$, use
$$
m_j(z_i^\delta-z_j^\delta)
\le M_0\delta\, z_i^{1+\delta}.
$$
This is immediate if $z_i\le z_j$. Otherwise apply weighted Young to $z_i^\delta z_j$ with weights $\delta/(1+\delta)$ and $1/(1+\delta)$ and subtract $z_j^{1+\delta}$. The drift is therefore bounded above by
$$
\left[-l e^{-\delta B}
+M_0 A\big(e^{\delta B}-e^{-\delta B}+q\delta e^{\delta B}\big)\right]\sum_i z_i^{1+\delta}.
$$
Choose $\delta$ so small that the bracket is at most $-l/2$. This choice modifies the potential only. Summing expectations proves $\mathbb E\sum_{n,i}e^{-(1+\delta)|X_i(n)|}<\infty$. Thus every absolute margin tends to infinity almost surely. Bounded jumps then give a permanent sign for every prompt. This calculation also applies if an independent idle probability is added, with rescaled constants.

### Time accounting

We use the following estimates with probability one. Let $M(n)=\max(0,\max_j X_j(n))$. Use the state just before the $n$th draw, with time sums starting at 1.
$$
\begin{split}
M(n)&\le(1+o(1))\log n,\qquad U_i(n)=O(\log n),\\
\sum_{n\le N}e^{M(n)}/n^2&=O(\log N),\qquad
\sum_{n\le N} e^{-|X_i(n)|}=O(\log N).
\end{split}
\tag{5}
$$

To prove these bounds put $Z_n=e^{X_i(n)}$. Only an own move can increase it. Its positive increment $J_n=(Z_{n+1}-Z_n)_+$ has conditional moments bounded by $C'$ and $C'Z_n$ for orders one and two by (2) and bounded jumps. Thus $\mathbb E Z_n=O(n)$. On the dyadic interval ending at $2^j$, the maximum is bounded by $Z_1+\sum_{n<2^j}J_n$, whose expectation is $O(2^j)$. Apply Markov and Borel–Cantelli with threshold $j^2 2^j$. Multiplication by the nonnegative inverse gives the $U$ bound. Also
$$
Z_{n+1}/(n+1)\le Z_n/n-Z_n/[n(n+1)]+J_n/(n+1).
$$
The centered sum of $J_n/(n+1)$ is $o(\log N)$ almost surely. Weight the martingale differences further by $1/\log(n+1)$, sum their variances using $\mathbb E Z_n=O(n)$ and apply martingale convergence and Kronecker's lemma. Summing the displayed inequality proves the third bound. For the last one use the number of own moves, which is $O(\log N)$. The sum of their conditional probabilities is of the same order or bounded by the conditional counting law. In detail, with cumulative conditional means $H_n$, centered indicators divided by $1+H_n$ have summable expected squared increments since $\sum \Delta H_n/(1+H_n)^2\le1$ using the right endpoint. On $H_n\to\infty$ use Kronecker. Finite compensator gives only finitely many events by the same martingale argument. Apply (2).

Call a set of times negligible if its sum of $1/n$ through $N$ is $o(\log N)$. Two useful consequences of (5) are as follows.

* On times when $X_i(n)\ge0$, the total weight with $|X_i(n)-\log n|>K_0$ is $O(e^{-K_0}\log N)$ with almost-sure constants independent of $K_0>0$. Use $e^{M(n)}/n^2$ on the high side and $e^{-|X_i(n)|}$ on the low side. For $X_i(n)<0$, the times with $X_i(n)>-\log n+K_0$ have the same bound.
* If a set $I$ satisfies $\sum_{n\in I,n\le N} e^{-M(n)}=o(\log N)$ then it is negligible by Cauchy–Schwarz against $e^{M(n)}/n^2$. In particular $\sum_n e^{-M(n)}$ diverges.

For a prompt $i$ satisfying (3), eliminate the other coordinates to get
$$
 X_i=c_i+\delta_i U_i-\lambda_i X_{-i},\quad
 \delta_i>0,\quad \lambda_i=-K_{i,-i}K_{-i,-i}^{-1}\ge0,\quad
 \lambda_i\mathbf1\le1.
$$
The coefficient $\delta_i$ is the positive Schur complement. Thus $X_i\ge c_i+\delta_i U_i-M$. If $U_i$ stayed bounded, $X_i$ would also be bounded above by the sign of the cross effects, so the conditional probabilities of an own move would have divergent sum. This contradicts bounded $U_i$. Now $U_i\to\infty$. On the negative times $e^{X_i}\ge e^{c_i+\delta_i U_i}e^{-M}$, so their sum of $e^{-M}$ is $o(\log N)$ by (5). Thus negative times for every such prompt are negligible. This argument includes equality in (3).

Whenever all negative times are negligible, $X/\log n$ tends to $\mathbf1$ in logarithmic density by the first consequence of (5), and $U/\log n$ tends in the same sense to $K^{-1}\mathbf1$. The latter convergence is ordinary convergence by monotonicity of $U$. For any fixed $0<\epsilon<1$ there are good indices on both sides of every large $n$ between $n^{1-\epsilon}$ and $n^{1+\epsilon}$, since each side has weight of order $\epsilon\log n$. Squeeze and let $\epsilon$ tend to zero. Then $X/\log n$ also converges ordinarily. This proves sufficiency in part 1 and gives the positive rates whenever success on all prompts is known.

## 3. Keeping some prompts active

Here is the uniform estimate needed for the converse. Fix a nonempty subset $S$ satisfying (4), allowing $S$ to be the full set. Write $T$ for its complement locally in this section. Suppose at some decision time, for a fixed $K_0$ and large $m$,
$$
|X_i-m|\le K_0\quad(i\in S),\qquad X_i\le -m+K_0\quad(i\in T).
\tag{6}
$$
There is a probability bounded below by a positive constant independent of $m$ and of these initial values that **no further move** occurs on $T$ and all of $S$ converge to success.

First run the process with $T$ silenced, keeping such prompt draws as idle steps. Denote new cumulative moves on $S$ by $W$, starting from zero, and let $r=r^S$. For sufficiently small $\epsilon>0$ and sufficiently large fixed $C_0$, with probability at least $1/2$ the following estimates hold on every epoch $j\ge0$, from $n_j=\lfloor e^m(e^j-1)\rfloor$ to $n_{j+1}$ additional draws,
$$
r_i((1-\epsilon)j-C_0)\le W_i
\le r_i((1+\epsilon)(j+1)+C_0+K_0).
\tag{7}
$$

For the upper bound, (5)'s positive-increment estimate up to $n_{j+1}$ bounds the probability that some $X_i$ exceeds $m+(1+\epsilon)(j+1)+C_0$ by $C e^{-\epsilon j-C_0}$, with $C$ depending on $K_0$. The sum can be made less than $1/4$. Multiply the margin inequality by $K_{SS}^{-1}$ to get the upper bound in (7).

For the lower bound, suppose it holds at the beginning of epoch $j$ and the upper bound has not failed. Since $W$ is nondecreasing, throughout this epoch
$$
X_i\ge m-K_0+(1-\epsilon)j-C_0
-B_i\big[2\epsilon j+1+\epsilon+2C_0+K_0\big],
\qquad B_i=\sum_{h\in S\setminus\{i\}}(-K_{ih})r_h .
$$
Use $K_{ii}r_i=1+B_i$. Choose $\epsilon$ small and then $m$ large. The lower bound is positive and grows linearly in $j$. Until coordinate $i$ reaches the next target $r_i((1-\epsilon)(j+1)-C_0)$, using the previous lower bound on the other coordinates gives
$$
X_i\le m+K_0+(1-\epsilon)j-C_0+K_{ii}r_i .
$$
Hence the conditional probability of this move at each trial is at least $c e^{-m-(1-\epsilon)j+C_0}$ up to either stop. The epoch has at least $c'e^{m+j}$ trials and reaching the next target needs at most a constant number of moves by the minimum positive step. Domination by independent Bernoulli trials up to the stop bounds the probability of missing the target **without** an upper-bound failure by $C\exp(-c''e^{\epsilon j+C_0})$. This comparison uses fresh uniform coins for the move test, extending with the lower success probability after stopping. In particular it does not condition on a future upper-bound event. Sum over coordinates and epochs to make the error below $1/4$. The lower bound holds initially. This proves (7).

Choose $\epsilon$ also small enough that $(1-\epsilon)D_i(S)>1$ for all $i\in T$. On the event just proved, $S$ converges to success. A silenced prompt's margin, computed along this trajectory, is bounded above in epoch $j$ by
$$
-m+K_0-D_i(S)((1-\epsilon)j-C_0).
$$
Its conditional move probabilities are at most $1/2$ for $m$ large and sum over all trials to a constant independent of $m$ by (2) and the epoch lengths. Given the silenced experiment, generate the missing groups independently at their scheduled times. The product probability of no such moves is uniformly positive, using $\log(1-z)\ge-2z$ for $0\le z\le1/2$. On this event the silenced and true trajectories agree. This proves the uniform estimate.

To reach (6) from any finite initialization, prescribe a finite sequence of moves only on $S$ with total multipliers within a constant of $m r^S$. Repeating one fixed nonconstant count on each prompt suffices by rounding. The event has positive probability by positive softmax probabilities at every finite iterate. The resulting margins satisfy (6) for a fixed $K_0$ and arbitrarily large $m$, since $D_i(S)>1$ outside. This proves sufficiency in part 2. In particular if (3) fails, take all prompts except a violating $i$ as $S$. This proves necessity in part 1.

## 4. Ruling out infinitely many unsuccessful moves

For part 2 in the reverse direction, once the excluded prompts stop moving, their contributions to $X_S$ are constant. All almost-sure estimates for the silenced chain apply on this event. One can couple from each deterministic finite history, imposing no conditioning on future draws, and take a countable union over possible last-move times and histories. Thus $X_S/\log n\to\mathbf1$ on joint success there, and $U_S/\log n\to r^S$. The asserted rates off $S$ follow. If $D_i(S)\le1$ for an excluded $i$, eliminating $U_S$ gives $X_i\ge c-M$ for a finite path constant. Its upper bound is finite. Equation (5) and conditional counting rule out finitely many moves, including at equality. This proves part 2.

For part 3, take the random set $B$ of prompts moving infinitely often. It is nonempty by conditional counting, and includes every prompt whose margin tends to positive infinity by the sign of the cross effects. Couple from the last outside moves as before. In the process restricted to $B$, with the other draws idle, it suffices to consider paths on which **every** remaining prompt moves infinitely often. Write $A$ for the subset of $B$ ultimately positive and $T=B\setminus A$. The potential argument makes these two groups exhaustive. Fix each possible partition in turn.

Suppose $T$ is nonempty. For some fixed integer $K_0$ there are arbitrarily late times when (6) holds with $m=\log n$ and $A$ in place of $S$. Indeed by (5) and the settled signs, the upper logarithmic density of exceptional times is at most a path constant times $e^{-K_0}$. Take the countable union over $K_0$.

If $D_i(A)\le1$ for every $i\in T$, eliminate $U_A$ in the restricted system. With a constant vector $c$ and a positive definite Schur complement $H$,
$$
X_T=c-\Lambda X_A+H U_T,\qquad
\Lambda=-K_{TA}K_{AA}^{-1}\ge0,\qquad
\Lambda\mathbf1\le\mathbf1 .
$$
For $A$ empty omit the middle term. Thus at these times $H U_T$ is bounded above coordinatewise by a constant depending on $K_0$. But $H^{-1}$ is the $TT$ block of $K_{BB}^{-1}$ and is nonnegative. This bounds $U_T$ above, impossible at arbitrarily late times.

Otherwise choose **one** $i\in T$ with $D_i(A)>1$. In particular $A$ is nonempty. We claim that whenever (6) holds as above at a sufficiently late time, the conditional probability of the following union is bounded below by a fixed positive constant.

* Prompt $i$ never moves again.
* Some prompt of $A$ subsequently becomes negative.

To see this, silence just $i$, leaving all of $T\setminus\{i\}$ free to act, and stop at the first negative margin in $A$. Up to this stop the **lower** bound in (7) holds on $A$ with probability at least $1/2$, in the sense that no epoch target fails before the stop. To verify this, repeat the lower-target argument with $r=r^A$ and $(1-\epsilon)D_i(A)>1$. A prompt of $A$ below its next target has margin between zero and $m+K_0+(1-\epsilon)j-C_0+K_{hh}r_h$ for that prompt $h$. Extra moves outside $A$ can only decrease the upper endpoint. The lower endpoint now comes from the stopping rule itself. Hence the same summable binomial errors apply without any upper control on $W$. Up to and including the draw inducing a stop, the silenced margin before each trial in epoch $j$ is bounded above by $-m+K_0-D_i(A)((1-\epsilon)j-C_0)$. This uses the lower bound on $A$ and the nonpositive additional effects from $T\setminus\{i\}$. The product argument from §3 gives a uniformly positive probability of no move of $i$ through this stop or forever if there is no stop. This proves the claim.

On paths with infinite movement of $i$ and permanently positive signs on $A$, the conditional probability of the union tends to zero. For the first event use the larger event of finitely many moves and bounded martingale convergence. For the second, for each fixed $N$ and all $n\ge N$ dominate it by the event of a negative margin in $A$ at some time after $N$. Apply the same convergence for each $N$, then let $N$ increase. This contradicts the uniform lower bound along the indicated subsequence. Thus $T$ must be empty. This proves part 3 without any condition on the ordering of the interference coefficients.

The conclusion concerns the sign and scale of each log odds. In particular, whenever (4) describes an outcome, prompts outside $S$ still occur infinitely often in the data. Their late groups give no learning signal. A training log of prompt counts alone cannot diagnose this loss.

## 5. How unlikely is a rescue?

Specialize to two prompts with respective fixed masses $\mu,1-\mu$. Denote the margins by $X,Y$, cumulative multipliers by $U,V$ and take
$$
K=\begin{pmatrix}a&-b\\-b&c\end{pmatrix},\quad
0<a<b,\qquad ac>b^2,\qquad X=x+aU-bV,\qquad Y=-L-bU+cV .
\tag{8}
$$
Here $x$ is fixed. Necessarily $c>b$. The coefficients in (3) are $b/c<1$ and $b/a>1$. The first prompt always succeeds eventually in the sense $p_X\to1$. The second either succeeds or makes only finitely many moves, with both outcomes of positive probability. In contrast $0\le b\le\min(a,c)$ and positive definiteness give joint success almost surely. Both cases can have identical initial margins, entropy, group size and step. Thus there is no general threshold determined by $(G,\eta,H_0)$ alone.

**Theorem 2.** Use (1) and let $\rho_L$ be the probability of joint success in (8). As $L\to\infty$,
$$
\log\rho_L\ \sim\ -\frac{L^2}{2(b+c)s_1}.
\tag{9}
$$
The equivalence includes variable $G\ge2$ and $0<\eta\le C$ with $\log G+|\log\eta|=o(L)$. In particular the leading exponent for large groups at fixed step scales as $\sqrt G$ in this regime. This is eventual recovery under exact whitening and the specified coupling, not the probability of one successful rollout.

We prove both inequalities. Observe the embedded process of moves, which has infinitely many steps since waiting at any finite state is geometric. Write $s=s_1$, so $s\le s_j\le\eta/2$ and $s_j\le j s$ for $1\le j<G$. Let $V_*=(L-|x|-\log G)/(b+c)$, positive for large $L$. Joint success requires crossing $V_*$. Before that crossing $Y<0$. While $V$ is fixed and below threshold, the probability the **next move** is on $Y$ with exactly $j$ successes is at most
$$
C\exp(j\log G-j|Y|+|X|)
\le C\exp\left(-j(b+c)(V_*-V)-(b-a)U\right).
\tag{10}
$$
Use the binomial bound $G^j e^{-j|Y|}$ and the first prompt's move probability at least $c_0 e^{-|X|}$. For the second bound use $|X|\le|x|+aU+bV$. If $r$ consecutive moves on $X$ precede that next $Y$ move, $U$ has increased by at least $rs$. Summing over $r\ge0$ bounds the probability of the prescribed next $Y$ count at any future move by $C(1+1/s)e^{-j(b+c)(V_*-V)}$.

For every count sequence up to and including the crossing, the sum of the exponents $j(b+c)(V_*-V)$ is at least
$$
s^{-1}\int_0^{V_*}(b+c)(V_*-v)\,dv .
$$
This is the decreasing left-sum bound using $j\ge s_j/s$, including an overshoot. At most $\lceil V_*/s\rceil$ counts are needed and each has at most $G$ possibilities. The log of all prefactors and the number of paths is $O((1+L/s)(1+\log G+|\log s|))=o(L^2/s)$. This proves the probability upper bound.

For a matching path we can prescribe a prompt at each move and choose a most likely mixed count for that prompt. Its conditional probability given that prompt moved is at least $1/(G-1)$. For choosing $Y$ the total negative log probability is bounded above by
$$
C+2\log G+(|Y|-|X|)_+
\tag{11}
$$
by (2), and likewise for choosing $X$. We give a path of $O(L/s)$ moves costing the integral in (9) to leading order.

First prescribe only $Y$ until $S=X+Y$ becomes nonnegative. This takes at most $1+(L-x)/[(c-b)s]$ moves. While $Y\le0$ the last term in (11) is bounded by $(L+|x|-(b+c)V)_+$. Once $Y>0$ but $S<0$ it is zero. Step lengths at least $s$ bound the sum by $(L+|x|)^2/[2(b+c)s]+O(L+1)$. At the first nonnegative $S$, both $|S|$ and the overshoot are bounded and $X$ is large negative. Introduce
$$
W=(b+c)X+(a+b)Y,\qquad D=X-Y .
$$
Every move increases $W$ by $(ac-b^2)s_j$. At this point $W=(c-a)X+(a+b)S$ is large negative. Choose $X$ when $S\ge0$ and $Y$ otherwise. Since these decrease and increase $S$ respectively, $|S|$ stays bounded. The cost term $||Y|-|X||$ is at most $|S|$. When $W$ first reaches zero the margins are bounded.

Now choose $X$ when $D\le0$ and $Y$ otherwise. Both $|D|$ and the cost beyond $C+2\log G$ per move stay bounded. Increase $W$ to
$$
W_0=C_0(1+\log G+|\log s|),
$$
for a sufficiently large constant. The entire prescribed part has cost at most $L^2/[2(b+c)s]+o(L^2/s)$, since $W_0=o(L)$.

Finally, there is probability at least $1/2$ of staying forever in $|D|\le\epsilon W$ from this last state, for a small fixed $\epsilon>0$. Inside this region both margins are positive and at least a constant times $W$, by solving for them. An exit requires an outward move from $|D|\ge\epsilon W-C_1$ since jumps are bounded and $W$ increases. There the more confident prompt would have to move. Its conditional probability is at most $C_2 G\exp(-\epsilon W)$ by (2), with constants absorbing $C_1$. Sum this bound over future moves using $W\ge W_0+(ac-b^2)rs$ after $r$ moves. The sum is below $1/2$ for a fixed large $C_0$. On no exit both margins tend to infinity. This proves the probability lower bound and (9).

The leading cost is paid while the two absolute margins are far apart, **before** either the second prompt becomes likely to be correct or the first becomes permanently confident. Replacing the random group by its expected direction loses this probability calculation.

## 6. Coverage time and crossover

In (8) let $p=\sigma(x)$, $w=\sigma(-L)$. The limiting change in **expected** $P_k$ for each fixed run specification is
$$
\Delta_k^\infty=\mu(1-p)^k-(1-\mu)\big[1-(1-w)^k-\rho_L\big].
\tag{12}
$$
Apply bounded convergence to the two possible limits. The expression is strictly decreasing in positive real $k$, with negative limit $-(1-\mu)(1-\rho_L)$. Its value at one is positive for large $L$. Writing $d=-\log(1-p)$, the unique positive real crossing satisfies
$$
k_*=\frac{L-\log L+\log(\mu d/(1-\mu))}{d}+o(1).
$$
Indeed substitute the displayed estimate plus and minus any fixed positive number in (12), use $1-(1-w)^k\sim k e^{-L}$ there and (9), and compare signs. The first integer with strictly negative change is $\lfloor k_*\rfloor+1$. For $b\le\min(a,c)$, positive definite $K$, both prompts reach one and there is no limiting inversion. This gives a geometric separation at identical initial entropy even for vanishingly small initial correct mass.

To measure time rather than the endpoint, fix $\ell>1$, $k=\lceil e^{\ell L}\rceil$ and $0<\gamma<1$. Let $\tau$ count groups to the first time the second prompt's pass-at-$k$ is at most $\gamma$, using infinity if never. Then under the conditions of Theorem 2
$$
\frac{\log\tau}{L}\ \longrightarrow\ \frac{a}{b}(\ell-1)
\quad\text{in probability}.
\tag{13}
$$
The chance of even one $Y$ move is at most $C G e^{-L+|x|}\sum_{r\ge0}\exp(-(b-a)rs)=e^{-L+o(L)}$ as an upper bound. Use (2) for the prompt odds until the first such move. With probability tending to one we therefore follow the chain with the second prompt silenced. There the threshold for $Y$ is $\operatorname{logit}(1-(1-\gamma)^{1/k})=-\ell L+O(1)$. Reaching it needs $U=(\ell-1)L/b+O(1)$ including the overshoot. Up to this point there are at most $O(1+L/s)=e^{o(L)}$ moves. The waiting times have geometric parameters $\mu h_G(x+aU)$, all bounded below by $\exp[-(a/b)(\ell-1)L-o(L)]$. The last wait has parameter at most $\exp[-(a/b)(\ell-1)L+o(L)]$ since the last increment is bounded. Conditional on the embedded counts, waits in the silenced chain are independent geometric variables. The mean bound and the union bound on success in too few trials give the two sides of (13). No mean hitting time is asserted for trajectories that might never cross.

These results concern a regime in which $w=o(1/G)$. The one-group calculation $(1-w)^G$ in [Zhou, §5](https://arxiv.org/pdf/2607.20543v1#page=5) motivates looking at this regime. The event of no evidence in one group, the event of no learning signal ever again, the probability of ultimate recovery and the distribution of the coverage time are different quantities.

## 7. An optimal entropy trajectory with clipped shared updates

We next give an exactly solvable control problem, including finite sampling and rejected groups. Unlike (8), this model has conflicting requirements on one degree of freedom. A shared logit $z$ controls the chance $p=\sigma(z)$ of token one. On a mass $\mu>1/2$ of prompts, token one is correct, on the rest token zero is correct, with $\mu<1$. Then
$$
P_k(z)=1-\mu(1-p)^k-(1-\mu)p^k,\qquad
H(z)=-p\log p-(1-p)\log(1-p).
$$
Use (1) with the group multiplier clipped at $s=s_1$. An allowed controller at each draw can keep the resulting update or suppress it, after observing the group. This is a mask on a **capped** group update, distinct from a likelihood-ratio clip and from changing arbitrary logits for free. Starting at $z_0$, states are $z_j=z_0+js$. With unchanged acceptance a mixed first-type prompt moves right, a mixed second-type prompt moves left. The probabilities of these two opportunities are $\mu h_G(z_j)$ and $(1-\mu)h_G(z_j)$. Only one move is possible per trial.

**Theorem 3.** For a horizon of $N$ groups, choose a maximizer $j_*$ of $P_k$ on the reachable grid $-N\le j\le N$. For $k=1$ take $N$. For $k\ge2$ compare the two grid neighbors of
$$
z_*=\frac{\log(\mu/(1-\mu))}{k-1}
$$
after restricting to the reachable interval. Always accept moves towards $j_*$ and reject every other move. This maximizes expected terminal pass-at-$k$ at horizon $N$ and at every shorter horizon. For the shorter horizons before the target is reachable, the best reachable grid point lies at the boundary towards the target. If the unconstrained best grid point is used, it optimizes all truncations of the same run.

Indeed the continuous objective as a function of $p$ is strictly increasing for $k=1$, and for $k\ge2$ it is strictly concave with the stated maximum by differentiation. Until the greedy controller first reaches its maximizing point, couple another controller to use the same group whenever at the same state. An alternative behind it cannot overtake it in one move, since the greedy controller never retreats and the step is a single grid edge. At equality the greedy decision keeps it at least as far along. The argument reverses for leftward travel. At and after arrival the maximal reward is secured. This proves domination in this coupling, even when alternative decisions depend on the whole sampled group, past and private coins.

In particular an optimal entropy trajectory is explicit as a stochastic process. Set $d=\operatorname{sign}(j_*)$ and let $S_0=0$ and $S_r$ be the sum of $r$ independent geometric waiting times, supported on the positive integers, with successive parameters
$$
q_j=\begin{cases}
\mu h_G(z_{dj})&d=1,\\
(1-\mu)h_G(z_{dj})&d=-1,
\end{cases}\qquad 0\le j<|j_*|.
$$
Then for time $t$ the optimal process has the law of
$$
H^*(t)=H(z_{d\,\max\{0\le r\le |j_*|:S_r\le t\}}).
\tag{14}
$$
The mean follows by summing the entropy increments from $j$ to $j+1$ along the path weighted by $\Pr(S_{j+1}\le t)$. For $j_*=0$ stay put. It can be optimal to increase entropy for a while and then decrease it, to only decrease it, or to stop far above zero for a large test budget. Even fixing $\mu$ and the initial entropy does not give the sign of the first change. Take a symmetric grid about zero and initial logits $\pm z$ with $0<z<z_*$ and a small enough step. Both move right when possible, with opposite entropy effects.

## 8. Exact minimax frontiers

A test budget must be specified or taken as an adversary's choice. One precise frontier, for a family of allowed test budgets $\mathcal K\subseteq\{2,3,\ldots\}$, is the smallest possible worst **positive** loss from the base at those budgets, subject to expected $P_1\ge g$. Here $g$ is a feasible absolute score. This includes each fixed $k$ by taking a singleton. Equivalently one can maximize the worst change without the positive part by dropping the zero comparison below. We give both a finite-training solution and a population solution.

### Finite training with the cap

For each possible target $j\in[-N,N]$ let $a_{jk}$ be the expected $P_k$ at time $N$ under its greedy rule, given by the hitting-time formula in §7 with $P_k$ in place of entropy. The exact value over randomized history-dependent masking policies is
$$
\min_{\lambda\ge0,\ \sum\lambda_j=1,\ \sum\lambda_j a_{j1}\ge g}
\ \sup_{k\in\mathcal K}\left(P_k(z_0)-\sum_j\lambda_j a_{jk}\right)_+ .
\tag{15}
$$
For a fixed budget at most two targets suffice, by linear programming with the one mean constraint when maximizing that budget's score. A mixture means choose one target at the start and follow its entire policy. This supplies an optimal entropy process for the constrained problem too.

To prove (15), any nonnegative weighted sum of finitely many scores $P_k$ is concave in $p$ and hence single-peaked on the grid. The coupling proof of Theorem 3 gives a maximizing target rule for this sum. Thus the score vector of any adaptive policy is coordinatewise dominated by a convex combination of the target vectors. Otherwise separate from their convex hull minus the nonnegative orthant. The separating vector must be nonnegative, a contradiction. For infinitely many budgets use the finite intersection property on the compact simplex of mixing probabilities, including coordinate one each time. This proves (15) and gives a finite linear program for any finite list. Truncating to budgets at most $K_0$ with the zero comparison retained costs at most $(1-p_{\min})^{K_0}$ in value, where $p_{\min}>0$ is the smallest success probability of either type on the reachable grid. A finite horizon and finite grid matter here.

### A shared strategy simplex without a training restriction

For a different control class let $w$ be a distribution on $m$ shared strategies, $Q_{ij}\in[0,1]$ the chance of success of strategy $j$ at prompt $i$ and $p=Qw$. Use $p^0=Qw^0$ for the base. Set $f=Q^\top\mu$, $F_k(w)=\sum_i\mu_i(1-(Qw)_i)^k$. Define the feasible polytope $W_g=\{w\ge0:\mathbf1^\top w=1,\ f^\top w\ge g\}$. Then the unrestricted minimax price is
$$
V(g)=\min_{w\in W_g}\sup_{k\in\mathcal K}\big(F_k(w)-F_k(w^0)\big)_+ .
$$
Randomizing training endpoints cannot improve this value by convexity of each failure probability. Here is an exact dual with a fixed bound on the number of adverse budgets. Allow a dummy index $0$ representing the zero function $L_0=0$ and set $L_k=F_k-F_k(w^0)$ otherwise. For a probability vector $\alpha$ on at most $m+1$ indices in $\mathcal K\cup\{0\}$, write $L=\sum_k\alpha_k L_k$. Then
$$
V(g)=\sup_{\alpha,\ u\in W_g}
\left[L(u)+\min_{v\in\operatorname{vert}(W_g)}\nabla L(u)\cdot(v-u)\right].
\tag{16}
$$
Thus a finite list of tangent slopes and the vertices certify a lower bound, while a feasible point gives an upper bound with its tail controlled below.

For finite $\mathcal K$, minimize the maximum, a convex function on a polytope. At a minimizer $u$, a convex combination of gradients of active indices has nonnegative dot product with every feasible displacement. Indeed, otherwise separate their compact convex hull from the closed cone of vectors nonnegative on feasible displacements. This gives a direction in the cone generated by feasible displacements with negative dot product against every active gradient. That cone is closed since the polytope is finitely generated. A sufficiently small step makes all active values decrease and the slack indices stay below the old maximum, a contradiction. By Carathéodory at most $m+1$ gradients are needed. The resulting expression equals the primal optimum. Conversely every expression in (16) underestimates the price by the tangent inequality. For general $\mathcal K$ the finite truncation values increase to the exact value by compactness. Any cluster point of their optimizers obeys every fixed budget constraint at the limiting value. This proves the supremum assertion without assuming attainment by finitely many budgets.

If some feasible $\hat w$ has all success probabilities at least $\delta>0$, a quantitative bound is available. Mix a truncated optimizer with weight $\epsilon\in[0,1]$ of $\hat w$. Old losses increase by at most $\epsilon$ by convexity and omitted losses for $k>K_0$ are at most $e^{-K_0\epsilon\delta}$. The price error is at most $\max(\epsilon,e^{-K_0\epsilon\delta})$. This gives a convergent finite calculation even when the candidate optimizer itself has zero coordinates of $Qw$.

## 9. When can every test budget improve?

There is a precise test for **some** strict pass-at-one improvement at zero price across all budgets, for any polytope of achievable success vectors with base $p^0$. A direction $v$ is feasible if $p^0+t v$ is achievable for all sufficiently small $t>0$. Such an improvement exists if and only if there is a nonzero feasible direction satisfying both conditions below.

1. At the lowest base success level among changed coordinates, **all** changed coordinates increase.
2. For every integer $k\ge1$,
$$
\sum_i\mu_i(1-p_i^0)^{k-1}v_i>0,
\tag{17}
$$
where the weight for $k=1$ is one.

Necessity follows by using the displacement to the better point. A decrease at the lowest changed level eventually dominates every possible gain, since the new failure base $1-p_i$ there exceeds every old failure base on changed coordinates. Strict concavity gives strict directional gain at the starting point for every $k>1$ with nonzero displacement even when endpoints tie. For sufficiency, choose a small segment keeping one increasing lowest-level coordinate strictly below every decreasing coordinate, with a uniform separation in failure bases. Its positive contribution to the derivative dominates all negative contributions for all sufficiently large $k$ uniformly along this segment. If there is no decreasing coordinate the conclusion is immediate. For the remaining finite list shorten the segment using (17). Thus a single policy improves all the scores. For a proposed $v$ the same geometric comparison reduces the tests in (17) to finitely many.

### A distinction about prompt floors

[Liu, §§2–3, Theorem 4 and equation (10)](https://arxiv.org/pdf/2610.39295v1#page=5) studies shared strategies, exclusive specialization and a prompt-floor program. The program correctly prices the **floor** constraint. Its maximizers need not trace the exact frontier for aggregate pass-at-$k$ loss. Consider
$$
Q=I_3,\quad \mu=(.5,.3,.2),\qquad w^0=(.25,.65,.10).
$$
Each strategy is the exclusive solver of a prompt. The hardest prompt is covered only by strategy three, with fitness $.20$ below base $.34$. Thus both specialization and fine coverage hold. At relative floor $.8$, maximizing $P_1$ pins the last two coordinates at their floors, giving
$$
w^F=(.40,.52,.08),\qquad P_1(w^F)=.372.
$$
This policy loses for large $k$ since $.92^k$ dominates $.90^k$. Yet
$$
w^A=(.41,.49,.10),\qquad P_1(w^A)=.372
$$
strictly improves **every** $P_k$ over the base. Along the line moving mass from strategy two to one the first success remains smaller than the second and has larger prompt mass, so the derivative of every $P_k$ is positive. In fact $w^A$ also beats $w^F$ strictly for every $k>1$. Along their joining line the marginal changes weighted by $\mu$ are $(.005,-.009,.004)$, and the only decrease comes at the strictly highest success probability, hence has the smallest derivative factor for $k>1$. Thus the minimax price at $.372$ is zero, while the relative-floor curve pays strictly more. Even the direction condition (17) can hold under exclusive specialization. There is still a per-prompt loss.

This comparison concerns the constrained frontier and any extension of a universal crossover to arbitrary updates. The restricted exponential fitness **tilt** in Liu's Theorem 3(c) would lower the hardest probability here, in agreement with that theorem. Our alternative is not that tilt. It is also reachable by a sampled controller. Allocate fixed probability $.10$ to strategy three, with the remaining $.90$ shared by a sigmoid for strategy one versus two. Keep only prompt-one mixed groups, clipping positive logit displacement at the target first probability $.41$. A mixed group has strictly positive displacement before the cap. The winning score is positive, and losing scores are nonpositive. On the compact starting-to-target interval the minimum mixed displacement and the mixed-prompt probability are positive at fixed $G,\eta$. The target is reached in finite time almost surely, and until then any positive progress improves all $P_k$. This gives an online example with a shared parameter.

## 10. Why the entropy law cannot be exact in general

[Cui et al., Eq. (6)](https://arxiv.org/pdf/2505.22617v1#page=6) report a reward law of the form $R=b-ae^H$ and describe intervention on a small fraction of tokens. Their entropy-drift identity alone cannot imply that law. Even in §7, $z$ and $-z$ have identical entropy but different rewards. There is a stronger obstruction that does not rely on pairing the two signs.

**Theorem 4.** On a finite tree with a finite prompt law, positive response lengths and affine logits along a real parameter line, no nonconstant distribution of responses can obey $R=b-a e^H$, $a\ne0$, on **any open interval** of that line. Here $R$ is the mean of a fixed bounded response reward. One may take $H$ to be conditional sequence entropy averaged over prompts, that quantity divided by the expected length, or the expectation of sequence surprisal divided by each realized positive length.

Every function here is real analytic on the entire line, so an interval identity extends to every real parameter $t$. At each node let the gap of an action be maximum slope minus its slope. For a leaf $y$ let $d_y$ be the sum of its gaps. Its probability is asymptotic to $c_y e^{-d_yt}$ for some $c_y>0$ as $t\to\infty$. These statements include prompt-dependent trees, with prompt index suppressed. If there is no positive gap the policy is constant. Otherwise let $\delta>0$ be the smallest positive leaf sum over positive-mass prompts. The probabilities of all zero-sum leaves differ from their positive limits by $O(e^{-\delta t})$. Indeed at any of their nodes a single nonmaximal choice followed by maximal slopes realizes that choice's gap as a leaf sum. Thus the positive-mass part of the limiting entropy changes by at most $O(e^{-\delta t})$, as do expected reward and length. Leaves with $d_y=\delta$ contribute a **positive** leading term proportional to $t e^{-\delta t}$ to the change in entropy. All higher gaps contribute less. This remains true with the stated length factors. Consequently
$$
H-H_\infty\sim c t e^{-\delta t}\quad(c>0),\qquad
R-R_\infty=O(e^{-\delta t}).
$$
Their ratio tends to zero, excluding the identity. A piecewise affine ray has the same obstruction on each nonconstant open piece by extending that piece's affine logits. This proof does not extend an identity from finitely many observed checkpoints.

The sampled dynamic model has its own terminal law. On an outcome in Theorem 1 part 2, put $R_\infty=\sum_{i\in S}\mu_i$, $e_i=\min(p_i,1-p_i)$ and $E=\sum_i\mu_i e_i$. The rates there show $R_\infty-R\sim E$ because the errors on excluded prompts decay strictly faster in exponent. With $H$ the mean binary entropy, expanding at zero gives
$$
H=E\log(1/E)+O(E),\qquad R_\infty-R\sim H/\log(1/H).
$$
Indeed the remaining term in $\sum_i\mu_i e_i\log(1/e_i)$ divided by $E$ is minus the relative entropy of $(\mu_i e_i/E)_i$ against $\mu$, bounded for finitely many prompts. The same terminal entropy zero can therefore accompany different final accuracies on runs from **one initialization**.

## 11. When an exponential is accurate

Here is a scaling mechanism with an explicit approximation regime for token entropy. Use a single vector token $y\in\{-M,\ldots,M\}^d$, with probability proportional to $\exp(-\|y\|_1/s)$, and a shared trainable scale $s>0$. A prompt carries a tolerance $u$ uniform in $[0,1]$ and the verifier accepts if $u\ge(\|y\|_1/(dM))^\nu$ for a fixed positive integer $\nu$. This is a deterministic binary reward given the prompt and response. The policy may translate its output by a known prompt-specific center, with the same box of offsets. Then for $s\to\infty$, $M/s\to\infty$,
$$
1-R=\frac{d(d+1)\cdots(d+\nu-1)}{(2 e d M)^\nu}
\exp\!\left(\frac{\nu}{d}H\right)
\left[1+O_{d,\nu}\left(1/s+e^{-M/(2s)}\right)\right].
\tag{18}
$$
Thus the unit exponent is obtained when the small-error power equals the number of scale coordinates. This is an intermediate-scale result. For any one finite alphabet it ceases to apply near full concentration.

To prove it, scale each absolute coordinate by $1/s$. For every integer $0\le j\le\nu$ the corresponding one-coordinate unnormalized sum of $(|y|/s)^j e^{-|y|/s}$ divided by $s$ equals $2j!$ up to the displayed error. Riemann-sum error on the half line is bounded by the integral of the absolute derivative times mesh, with a correction of at most one mesh at zero for $j=0$. For the tail use $x^j e^{-x}\le C_j e^{-x/2}$ and sum the geometric series. Normalize to obtain moments $j!$ up to the same order. Independence and the multinomial formula give the rising factorial in (18) for the $\nu$th moment of $\|Y\|_1/s$. Also $H=d\log(2s)+d$ up to that error by the normalizer and mean radius. Average over $u$ and eliminate $s$.

This path is compatible with finite-group learning. The score in $\log s$ is centered radius divided by $s$. In a mixed group every success has smaller radius than every failure. Hence their empirical covariance with reward is strictly negative, with or without positive standardization. Every refreshed update weakly decreases scale. Equation (18) follows from the shape of the distribution and the tolerance law, not from a regression on the resulting checkpoints. [Liu, Theorem 5](https://arxiv.org/pdf/2610.39295v1#page=5) also derives a variable exponential slope for a fitness tilt with near-optimal crowding. Here the exponent and error come from the finite token grid and the binary verification rule.

## 12. Escaping zero support

For finite logits with a fixed softmax vocabulary, a nonempty finite correct set already has positive probability. An empty correct set or one behind a permanent structural mask cannot be reached. Fixed-support tilting obeys the corresponding restriction, as in [Ni et al.](https://arxiv.org/pdf/2510.15990v1#page=4). Small positive mass and exact zero require different analyses.

**A general discovery identity.** Fix a target prompt, withhold its positive responses and simulate the training process feeding that prompt only all-failure groups from its conditional failure law. Leave all other decisions and draws unchanged. For $p=1$ use any continuation with zero weight. If the target probabilities on its occurrences along this simulation are $p_j$, then the probability of no discovery through any fixed number of training groups equals
$$
\mathbb E_{\rm simulation}\prod_{j\ \rm occurring}(1-p_j)^G .
$$
This follows by sequential conditioning, including the possibility that the decisions use all observed tokens. By bounded convergence eventual nondiscovery has positive probability exactly when the simulated trajectory has positive probability of no forced success and $\sum_j Gp_j<\infty$, by the infinite-product test. For the no-move analogue in (1), one can silence the target entirely and use $\prod_j(1-h_G(X_j))$. These formulas account for indirect changes to the rare prompt while direct evidence is absent.

**A graph test for activation.** Drop the sign restriction on $K$. Keep some always-live logistic prompts and allow others with margins $m_i=x_i+u_i^\top\theta$ and success probability
$$
p_i=\frac{(m_i)_+^2}{1+(m_i)_+^2}.
$$
The latter can start exactly at zero. On a mixed group with $m_i>0$ the log-odds derivative is $2/m_i$, so the update on that prompt is a positive multiple of $u_i$ under (1), with the additional factor $2/m_i$. Closed prompts have only failures and zero update. Assume nonzero features, positive prompt masses and finite initial margins. Connect $i$ to $j$ when $u_i^\top u_j>0$. There is positive probability of activating a given prompt in finite time **if and only if** it is reachable from an initially live prompt in this graph.

For necessity take the first opening outside the reachable set. Its margin must have increased under a move from a live prompt, giving a positive edge. For sufficiency repeat one mixed count at a live source. The source improves itself, stays live and can generate unbounded cumulative movement in its own direction along such a prescribed sequence. For the gated form this follows since a bounded cumulative movement would bound $m_i$ above and thus bound every increment away from zero. Every finite prefix has positive probability. Continue along a path, allowing earlier prompts to switch off. This graph test concerns positive probability. Almost-sure activation requires more care.

With nonnegative cross inner products and **only gated prompts**, all reachable vertices open almost surely. After a vertex opens its margin never falls and is at least its opening value plus $K_{ii}U_i$. For a live vertex a move has probability of order $(1+m_i)^{-2}$ and adds a quantity of order $(1+m_i)^{-1}$ to $U_i$, with constants allowed to depend on the positive opening value. Consequently the conditional expected increment of $(1+U_i)^4$ is bounded by a constant. Expand the fourth power and use $1+U_i\le C(1+m_i)$. Condition on the finite opening history and apply Markov and Borel–Cantelli at dyadic times, using monotonicity between. For every fixed $\epsilon>0$, all $U_i=O(n^{1/4+\epsilon})$ almost surely, including never-opened vertices with zero moves. All margins obey the same upper bound. A live vertex then has conditional expected movement at least a path-dependent positive constant times $n^{-3(1/4+\epsilon)}$. Choose $\epsilon<1/12$. The conditional counting argument of §2 works for these bounded nonnegative increments too, since their conditional second moments are at most a constant times their conditional means. Thus every live vertex transmits unbounded cumulative movement almost surely. Apply induction along paths.

Even with nonnegative inner products, a logistic relay can fail to transmit with positive probability. Take two logistic prompts with features $(1,0),(2,1)$ and one closed gate with feature $(0,1)$, margin $-1$ initially. Silence the second prompt. The first log odds grow as $\log n$ by the one-prompt result, allowing other prompt draws to be idle. The second log odds grow as $2\log n$, so its mixed-group probabilities are summable. With positive probability it never moves, leaving the gate closed forever. Its success went up too quickly to remain an effective teacher.

**An algebraic test.** If the other prompts are always-live logistic sources following (1) and the target has probability $f(\theta)^2/(1+f(\theta)^2)$ for a polynomial $f$ of degree at most $d$, starting at $f(0)=0$, then finite activation has positive probability exactly when $f$ does not vanish identically on the span of the source features. In that case at most $d$ source moves suffice on some path. Indeed the polynomial $f(s_1\sum_i n_i u_i)$ in the counts has degree at most $d$. If zero at every nonnegative integer vector of sum at most $d$, its expansion in products of binomial polynomials $\prod_i\binom{n_i}{a_i}$ has all coefficients zero by triangular evaluation in increasing total degree. Otherwise the witnessing counts are realized by a finite sequence of single-winner groups. Necessity follows from the span restriction before activation. The polynomial condition is substantive. An analytic gate can instead have zeros at every reachable lattice point for a fixed step.

## 13. Boundaries

The interference criterion uses a positive definite Gram matrix with nonpositive off-diagonals, one prompt per group and fixed finite-group updates. Equation (9) treats a two-prompt subfamily, and (13) a specified quantile-scale loss of coverage. Equations (14)–(16) optimize different control classes. A general shared network, different clipping rules, an adaptive optimizer or a different cost of a new prompt require their own feasible sets and observation laws. The entropy calculation in (18) is a mechanism under explicit assumptions, without a claim that those assumptions hold on any particular benchmark.
