# When a confidence gap makes information-directed sampling explore too much

## 1. Three readings of the question

**Under the literal action-set quantifier, both uniform bounds fail.** The frozen setup puts a unit bound on the parameter alone. With unbounded actions this already matters in dimension one. For $M>2$ take actions $\{-M,1-M,M-1,M\}$ and parameter either $1$ or $-1$. Both instances have minimum gap one and optimal allocation cost zero. A weight $2/M^2$ on the best action alone distinguishes every alternative, which must reverse the sign or tie at zero. The first action has the same distribution under both signs. Their first-round expected regrets average to $M$. Thus one instance has expected regret at least $M$ even at horizon two. The proposed right sides there are bounded independently of $M$.

Even a diameter bound leaves a question about a large offset common to all actions. Section 10 proves a sharp logarithmic dependence on action scale for the pairwise rule at fixed dimension with diameter at most one, and gives a radius that removes this dependence. For the standard unit-norm model the choice of gap bound matters even with two independent arms. The following three rules use **exactly the same information gain**, confidence radius and minimization over distributions. None has a separate exploration schedule.

* With the gap used in exploration by [Kirschner, Lattimore, Vernade and Szepesvári, pp. 11–13](https://arxiv.org/pdf/2011.05944v1#page=11), the answer for the stated log information gain is **no**. On two orthogonal arms the expected regret grows as $\sqrt{T\log T}$. We give the leading constant on every fixed finite instance with nonzero best action and rank at least two.
* The same negative conclusion holds with the difference of an upper and a lower confidence bound, as in [Kirschner and Krause, §4](https://proceedings.mlr.press/v75/kirschner18a/kirschner18a.pdf#page=7), with twice the leading constant.
* With an upper bound computed directly for each **difference of actions**, the answer to the second bound is **yes for actions of norm at most one and horizons of at least two**. This is the gap construction in [Kirschner, Lattimore and Krause, p. 4 and Appendix B.1](https://proceedings.mlr.press/v125/kirschner20a/kirschner20a.pdf#page=4). We prove a finite-horizon single-log bound, and on orthogonal arms we determine the exact coefficient. It can exceed any fixed multiple of the optimal instance coefficient.

The frozen question specifies a regularized least-squares gap bound without giving its formula. These are actual distinctions between published choices. The comparison here is with the plain ratio applied every round, using the observations from every round. The asymptotically optimal algorithm in the question's primary paper uses a different information criterion, local time and a separate exploitation test. Its success is consistent with all our conclusions.

### Model and rules

Let the finite set consist of distinct vectors $x_i\in\mathbb R^d$ of norm at most one. Let $\|\theta\|\le1$. Conditional on the chosen action $i$, observe $\mu_i+\epsilon_t$ where $\mu_i=x_i^\top\theta$ and $\epsilon_t$ is a fresh standard normal. Assume a unique best action $*$, at least two actions, and write $\Delta_i=\mu_*-\mu_i$, $\Delta=\min_{i\ne *}\Delta_i$. Put $R_n=\sum_{t\le n}\Delta_{A_t}$, the random pseudo-regret. Its expectation is also the expected regret against the best mean. All limits of random regret below concern this pseudo-regret.

At the start of round $t$, write $N_i=N_i(t)$ for previous pull counts, and use the following notation, suppressing $t$ where possible.
$$
 V=I+\sum_i N_i x_i x_i^\top,\qquad
 \widehat\theta=V^{-1}\sum_{s<t} x_{A_s}Y_s,\qquad
 m_i=x_i^\top\widehat\theta,\qquad v_i=\|x_i\|_{V^{-1}} .
$$
Use the confidence radius from equation (13) of the primary paper with error level $t^{-2}$ and the information in the question,
$$
 B=B_t=1+\sqrt{4\log t+\log\det V},\qquad
 I_i=\log(1+v_i^2),\qquad U=\max_j(m_j+Bv_j).
 \tag{1}
$$
All logarithms are natural. A singleton has zero regret and needs no minimum positive gap. We use $\log(en)$ for an all-horizon upper bound. This is within a constant factor of $\log n$ for $n\ge2$. Literally $\log 1=0$ would preclude the second bound at one even for two coordinate vectors with interchanged means. The first two scores are the endpoints of the family
$$
 g_i=U-m_i+\rho Bv_i,\qquad 0\le\rho\le1 .
 \tag{2}
$$
We call these the separate scores because uncertainty is assessed on the individual actions. For $\rho=0$ this need not upper bound every true gap on the confidence event. We allow for this in the proof. The third score is
$$
 h_i=\max_j\{m_j-m_i+B\|x_j-x_i\|_{V^{-1}}\}.
 \tag{3}
$$
The term $j=i$ is included. We call this the pairwise score. Both $h_i$ and $\min\{1,h_i\}$ will be covered by the finite-time positive result. Unit clipping agrees with the bounded-gap convention in the partial-monitoring paper. With gaps as large as two it still gives an upper bound up to a factor of two. We give the exact orthogonal-arm asymptotics first for the unclipped score, then for the capped score in §9.

In all cases write $g$ for the score actually used. Pick any minimizer $p$ over probability vectors of
$$
 \Psi(p)=G^2/J,\qquad G=\sum_i p_i g_i,\quad J=\sum_i p_i I_i,
 \tag{4}
$$
and draw $A_t$ from $p$. If some score is zero, use any distribution on zero-score actions. This is the convention $0/0=0$, with a positive numerator over zero assigned infinity. Any history-measurable tie rule is allowed. Randomization among minimizers can be included in the information just before the action draw. For (2) a zero score can occur only for the zero vector. For (3) certification of an action by all pairwise comparisons is expressed within the score itself.

### Results

**Theorem 1 (separate scores).** Suppose $x_*\ne0$, the arms span dimension $r\ge2$, and $k=r-1$. With (2), for fixed $\rho$, almost surely and in mean,
$$
 \frac{R_n}{\sqrt{n\log n}}\ \longrightarrow\
 \frac{2k}{k+4}(1+\rho)\sqrt{5+k/2}.
 \tag{5}
$$
In particular the two-arm coefficient at $\rho=0$ is $2\sqrt{11/2}/5$. Section 3 gives an explicit lower bound at finite horizons. For an example that also meets the unit diameter conventions of the primary paper, use half the coordinate vectors and parameter $(1/4,0)$ in the square $[-1/3,1/3]^2$. The same limiting coefficient applies. With nonzero best action and $r=1$, expected total regret is finite for a fixed instance. With $x_*=0$ the logarithmic upper bound in Theorem 2 holds.

**Theorem 2 (pairwise scores).** With (3), with or without unit clipping, for every $n\ge1$,
$$
 \mathbb E R_n\ \le\ C d(d+5)^3\,\frac{\log(en)}{\Delta}.
 \tag{6}
$$
Here and below $C$ can be a different universal numerical constant at each use. The dimension power is an upper bound. There is no dependence on the number of actions or the conditioning of the action matrix in (6).

**Theorem 3 (orthogonal arms and robustness).** Take the coordinate vectors in $\mathbb R^K$ as actions and the unclipped score (3). One may also add the same nonnegative floor $f_t=\kappa(\log t)/t$ to **all** scores before minimizing (4), for any fixed $\kappa\ge0$. Define
$$
 L=\max\{10/\Delta,\ \kappa/2\},\qquad
 \Delta_i c_i+\sqrt{5c_i}=L,\qquad c_i>0\quad(i\ne *) .
 \tag{7}
$$
Almost surely and in mean,
$$
 \frac{N_i(t)}{\log t}\longrightarrow c_i\quad(i\ne *),\qquad
 \frac{R_n}{\log n}\longrightarrow\sum_{i\ne *}\Delta_i c_i .
 \tag{8}
$$
At $\kappa=0$ this answers the leading-constant question for these actions. A positive floor up to $20(\log t)/(t\Delta)$ makes no difference to this coefficient. Larger fixed multiples change it. The perturbed version is a sensitivity calculation. It needs no change to the sampling optimization.

One way to understand the separation is to watch the score of the best action *after* the best action has been identified with high confidence. With (2) it still costs about $(1+\rho)B/\sqrt t$ in the numerator before squaring. With (3) its score can be exactly zero. We quantify the cost of the first behavior and the sampling allocation under both behaviors.

## 2. Tools for the proof

### The allocation identity

When all scores are positive, $J>0$ at the minimum. Set $s=G/(2J)$ for this round. We will use
$$
 g_i-sI_i\ \ge\ G/2,\qquad
 g_i-sI_i=G/2\ \ \text{if }p_i>0,\qquad G\le 2\min_i g_i .
 \tag{9}
$$
These are the familiar IDS conditions of [Kirschner et al., Lemmas 4 and 6](https://arxiv.org/pdf/2011.05944v1#page=19). Indeed the right derivative of (4) toward a point mass at $i$ has the sign of $g_i-s I_i-G/2$. Averaging the inequalities gives equality. This argument does not require selecting a minimizer with small support.

For later use suppose action $*$ has positive information and $b_i=g_i-g_*>0$ for every $i\ne *$. Suppose also $g_*<\min_{i\ne *}b_i$. Then $p_*>0$ by (9). If
$$
 \lambda=\max_{i\ne *}\frac{I_i-I_*}{b_i}>0 ,
$$
the total estimated excess paid by the distribution is
$$
 \sum_{i\ne *}p_i b_i=[g_*-2I_*/\lambda]_+ .
 \tag{10}
$$
In fact $s\lambda\le1$ by subtracting the equality at $*$, with equality whenever a suboptimal arm is played with positive probability. The equality at $*$ also gives the left side as $g_*-2sI_*$. If $p_*=1$, then $s=g_* /(2I_*)$ and the bracket is nonpositive. If $\lambda\le0$ there is only the pure choice $*$. Formula (10) is the several-action form of the two-action calculation in their Lemma 3. Whenever there is suboptimal sampling, each suboptimal arm in support maximizes the displayed ratio. The same conclusions hold when $g_*=0$ with our zero convention, bypassing (9).

### Confidence and information

At any $t\ge2$, for $a>0$ define $B'_t(a)=1+\sqrt{2a\log t+\log\det V}$. The probability of
$\|\widehat\theta-\theta\|_V>B'_t(a)$ is at most $t^{-a}$. For completeness, let $S=\sum_{l<t}x_{A_l}\epsilon_l$. For every vector $z$ the exponential
$\exp(z^\top S-z^\top(V-I)z/2)$ has mean one by sequential conditioning. Integrate against a standard Gaussian in $z$ and complete the square. This gives $\mathbb E[\exp(\|S\|_{V^{-1}}^2/2)/\sqrt{\det V}]=1$. Apply Markov and use $\|\theta\|_{V^{-1}}\le1$ in the ridge error. This is the Gaussian mixture proof of the self-normalized bound used in [(12)–(13) of the primary paper](https://arxiv.org/pdf/2011.05944v1#page=12).

We use $v_i^2/2\le I_i\le v_i^2$ because $v_i\le1$, and
$$
 \sum_{l\le n} I_{A_l,l}=\log\det V_{n+1}\le d\log(1+n).
 \tag{11}
$$
The identity follows from the determinant lemma and the bound from the eigenvalues. Write $J_l$ for the conditional mean information. For every $u>0$,
$$
 \Pr\left\{\sum_{l\le n} J_l>2d\log(1+n)+2u\right\}\le e^{-u}.
 \tag{12}
$$
Indeed for $0\le X\le1$ and its conditional mean $\bar X$, $\mathbb E[\exp(\bar X/2-X)\mid\text{past}]\le1$ by the chord bound on $e^{-X}$. Multiply over the successive observations. This also bounds the cumulative conditional probability of any adapted sequence of events by twice its realized count plus $2u$ except on a set of probability $e^{-u}$, for each fixed $n$. In particular we may use $u=3\log(n+1)$ eventually almost surely by summability.

We will use the bounded-difference inequality for sums of martingale differences from variables in an interval of length $D$. The probability the absolute partial sum ever reaches $b$ up to time $n$ is at most $2\exp(-2b^2/(nD^2))$ by the conditional Hoeffding exponential and stopping at the first crossing. Using endpoints $n=2^j$ and $b=\eta\sqrt{2^j\log(2^j)}$ gives a summable series for every fixed $\eta>0$. Thus such sums are $o(\sqrt{n\log n})$ almost surely, by interpolation and then letting $\eta$ decrease to zero. They are also $O(\sqrt n)$ in second-moment norm by orthogonality.

## 3. A finite counterexample

Use $x_*=(1,0)$ and $x_1=(0,1)$ with $\theta=(1/2,0)$. No small gap or ill-conditioned action matrix is required. For every $\rho\in[0,1]$, integer $n\ge 2^{20}$ and $H=\sqrt{n\log n}$, we claim
$$
 \Pr\{R_n\ge H/4096\}
 \ \ge\ 1-\frac4{e^{9/2}-1}-e^{-H/320}.
 \tag{13}
$$
This is already enough to rule out both logarithmic bounds for (2).

Use independent infinite sequences of normal noises, one per arm, reading the next entry at a pull. With probability at least $1-4/(e^{9/2}-1)$, both sequences have every prefix average in $[-3,3]$, by Gaussian tails and a geometric sum. Fix any such sequences. We can still sample each distribution using fresh independent uniforms. In particular $m_*-m_1\le 7$ at all times, including zero counts.

Write $h=H/n$. In any round $t>n/2$ with $N_1<H/2048$, we have $N_1+1\le H/1024$ since $H\ge2048$, and $N_*+1=t-N_1\ge n/3$. Consequently
$$
 I_*\le3/n,\quad I_1\ge512/H,\quad
 g_*\ge Bv_*\ge h,\qquad
 g_1-g_*\le7+Bv_1\le14+g_* .
$$
The last inequality follows from $U\ge m_1+Bv_1$. If $g_1\le g_*$, the more informative arm $1$ is strictly preferred. Otherwise [the two-action optimum](https://arxiv.org/pdf/2011.05944v1#page=19) is the projection to $[0,1]$ of
$$
 \frac{g_*}{g_1-g_*}-\frac{2I_*}{I_1-I_*}
 \ \ge\ h/15-6h/509\ \ge\ h/20 .
$$
This formula follows also by differentiating (4) in the mass on arm $1$. Its derivative has the sign of an increasing affine function vanishing at the displayed unconstrained choice.

Use the left end of the unit interval for drawing arm $1$. Until the count threshold is reached we dominate the independent events that each uniform in that half is at most $h/20$. Their expected number is at least $H/40$. The chance of fewer than half that expectation is at most $e^{-H/320}$ by the multiplicative Chernoff inequality. Whenever the count reaches $H/2048$, the accumulated regret is at least $H/4096$. This proves (13).

## 4. Why the separate scores keep sampling all directions

We prove (5) for a nonzero best arm. In §§4–6 implicit constants may depend on the fixed instance. Let $r_t=\sum_i p_i\Delta_i$ be the conditional expected regret, and take the good confidence event at time $t$ with $a=2$ in §2. We first establish some estimates valid outside events of probability $O(t^{-2})$ at each sufficiently large time. This precision will also control expectations.

### A preliminary concentration estimate

On a good round, $U\ge\mu_*$, so $\Delta_i\le g_i+Bv_i$. At a maximizing arm $j$ for $U$ the score is $(1+\rho)Bv_j$. If $v_j=0$, its score is zero and that choice incurs zero regret on the good event. In the other case its ratio is at most $8B^2$. Comparison in (4) and Cauchy–Schwarz give
$$
 G\le\sqrt8 B\sqrt J,\qquad r_t\le(\sqrt8+\sqrt2)B\sqrt J.
 \tag{14}
$$
In fact when $x_*\ne0$, the first zero-score possibility cannot arise on a good event. The only possible zero action would have mean zero and be strictly suboptimal, so $\mu_*>0$ if it is present.

For large $t$, use the block $\lceil t/2\rceil\le l<t$. The probability that more than $t/16$ of these rounds fail confidence is $O(t^{-2})$ by Markov, since their expected number of failures is $O(1/t)$. Except with probability $O(t^{-3})$, $\sum_{l<t}J_l=O(\log t)$ by (12). From (14), Cauchy–Schwarz and $B_l\le C\sqrt{\log t}$, the sum of the conditional probabilities of suboptimal plays over the good rounds of this block is $O(\sqrt t\log t)/\Delta$. Bound the contribution of the failed rounds by their count. Except with exponentially small further probability, the difference of the actual suboptimal count from its full conditional sum is at most $t/16$ by the bounded-difference inequality. It follows that $N_*(t)\ge t/4$ outside events of probability $O(t^{-2})$.

To bound leverage on **every** arm use a floor on the score. A nonzero arm $i$ has $v_{i,l}\ge\|x_i\|/\sqrt{l}$, since $V_l\preceq l I$. Its score is at least $B_l v_{i,l}$. The zero arm, if present, has score at least $\mu_*>0$ on good rounds. Hence on good rounds of the block all scores are between $c B_l/\sqrt t$ and $C B_l$, for constants $c>0$ and $C<\infty$. The upper bound follows from confidence and bounded means. For each $i$, (9) now gives
$$
 J_l\ \ge\ \frac{G_l I_{i,l}}{2g_{i,l}}\ \ge\ c'\frac{I_{i,t}}{\sqrt t} .
$$
The information of a fixed arm cannot increase with time. Sum on the same good rounds. Since their number is at least $t/3$ for large $t$, we have proved
$$
 N_*(t)\ge t/4,\qquad
 \max_i v_{i,t}^2\le C'\frac{\log t}{\sqrt t}
 \tag{15}
$$
except with probability $O(t^{-2})$. We can include the confidence event at round $t$ itself at the same cost.

### Consequences

On this event $B_t\max_i v_{i,t}=o(1)$ with a deterministic bound. For all sufficiently large $t$ the empirical maximizer and the maximizer defining $U$ are both $*$. Thus
$$
 g_*=(1+\rho)Bv_*,\qquad b_i=g_i-g_*=\Delta_i+o(1)\quad(i\ne *) .
 \tag{16}
$$
Also $v_*^2\le1/N_*$ by comparing $V$ with the matrix using just the best arm. Since $G\le2g_*$, we get $r_t\le C\sqrt{\log t/t}$ from (16). The sum of the numbers of exceptional times has finite expectation, including a possible fixed initial segment. Consequently, with probability one, (15)–(16) hold eventually and
$$
 R_n=O(\sqrt{n\log n}),\qquad N_*(t)/t\longrightarrow1 .
 \tag{17}
$$
Here we used the martingale bound of §2 to compare $R_n$ with $\sum_{t\le n}r_t$. Moreover $R_n/\sqrt{n\log n}$, $n\ge2$, is uniformly integrable. Its conditional-sum part is bounded by a constant plus an integrable random variable and its centered part tends to zero in second-moment norm.

If the arms span only one dimension, write $x_i=a_i x_*$. Then $I_i\le 2 a_i^2 I_*$, and eventually on the same events $\max_{i\ne *}(I_i-I_*)/b_i\le C I_*$. Since $g_*=o(1)$, (10) gives no suboptimal play there. Summing the exceptional probabilities proves the rank-one assertion.

## 5. The design paid for by regret

Suppose $k=r-1\ge1$. Work on any path satisfying the eventual conclusions of §4 and the support rules at every draw, an event of probability one. Restrict to the span of the arms. In coordinates with first direction $x_*/\|x_*\|$, write $x_i=(a_i,z_i)$ and
$$
 W=I_k+\sum_{i\ne *}N_i z_i z_i^\top,\qquad
 b=\sum_{i\ne *}N_i a_i z_i,\qquad
 D=1+\sum_i N_i a_i^2-b^\top W^{-1}b .
$$
Here $D$ is the Schur complement. By minimizing the quadratic form over the final $k$ coordinates for first coordinate one, we have
$1+N_* a_*^2\le D\le 1+\sum_i N_i a_i^2$. Therefore $D\sim t a_*^2$. Inverting the blocks gives
$$
 v_i^2=z_i^\top W^{-1}z_i+
    \frac{(a_i-b^\top W^{-1}z_i)^2}{D},
 \qquad v_*^2\sim1/t,\quad I_*\sim1/t .
 \tag{18}
$$
Write $R=R_{t-1}=\sum_{i\ne *}N_i\Delta_i$. The projected vectors span $\mathbb R^k$. We have $\|W\|\le1+R/\Delta$ and $b^\top W^{-1}b\le\sum_{i\ne *}N_i a_i^2\le R/\Delta$. By (15) and (18), $R\to\infty$. In particular, for $z_i\ne0$ the first term on the right of (18) is at least $c_i'/R$ for some fixed $c_i'>0$. The second is bounded by
$O(1/t)+O(R/t)\,z_i^\top W^{-1}z_i$, by Cauchy–Schwarz in $W^{-1}$. It is negligible relative to the first by (17). If $z_i=0$, $I_i=O(1/t)$.

Put $u_i=z_i/\sqrt{\Delta_i}$ for the suboptimal arms. Uniformly over this finite set with $z_i\ne0$ we obtain
$$
 \frac{I_i-I_*}{g_i-g_*}=(1+o(1))u_i^\top W^{-1}u_i .
 \tag{19}
$$
The left side for a suboptimal collinear action is $O(1/t)$. It cannot maximize the slope eventually. By (10), **every actual suboptimal draw** then adds $\Delta_i u_i u_i^\top$ to $W$ in a direction achieving at least $1-o(1)$ of the largest projected leverage. This argument concerns the action that was drawn. There is no need to replace random counts by their expectations.

### Convergence of the projected information matrix

Let $\mathcal H$ be the convex hull of the $u_i u_i^\top$ for $i\ne *$. It contains a positive definite matrix. Let $A_0$ maximize determinant there. The maximum is positive and the maximizing matrix is unique by strict concavity of log determinant on the positive definite cone. We prove
$$
 A=W/R\longrightarrow A_0,\qquad
 m(A):=\max_{i\ne *}u_i^\top A^{-1}u_i\longrightarrow k .
 \tag{20}
$$
This is a version of [Wynn’s sequential design argument](https://doi.org/10.1214/aoms/1177696809), with approximate maximizing directions. We use the [Kiefer–Wolfowitz equivalence](https://doi.org/10.4153/CJM-1960-030-4) between the determinant and maximum-variance criteria. The steps here have different sizes because one step is charged its actual regret.

Index the updates by successive suboptimal draws, ignoring the initial zero-regret segment. The distance of $A$ to $\mathcal H$ is at most $\|I_k\|/R$. Put $F=\log\det A$, $F_0=\log\det A_0$. By compactness and continuity of determinant, $\limsup F\le F_0$. The supporting plane bound for log determinant gives
$$
 m(A)\ge \operatorname{tr}(A^{-1}A_0)\ge k+F_0-F .
$$
When drawing $i$ put $w=\Delta_i/R$. By the determinant lemma
$$
 F_{\rm new}-F
 =\log(1+w u_i^\top A^{-1}u_i)-k\log(1+w)
 \ \ge\ w\{(1-\epsilon)m(A)-k\}
$$
for some $0\le\epsilon=o(1)$. Indeed (19) gives the approximate maximization, and $w u_i^\top A^{-1}u_i=z_i^\top W^{-1}z_i=o(1)$ by (15). This last observation avoids assuming a bound on the condition number of $A$.

Thus $e=F_0-F$ satisfies $e_{\rm new}\le(1-w(1-\epsilon))e+wk\epsilon$. For any $\eta>0$, eventually $k\epsilon\le(1-\epsilon)\eta$ and $0<w(1-\epsilon)<1$. The positive part of $e-\eta$ contracts by the displayed factor. The sum of $w$ diverges since $R$ grows by increments in $[\Delta,2]$ and tends to infinity. This proves $F\to F_0$ and gives $A\to A_0$ by uniqueness. At $A_0$ the directional derivative toward each $u_i u_i^\top$ is nonpositive, so $m(A_0)\le k$. Its average leverage under a representation of $A_0$ is $k$. This proves (20).

In particular $\lambda$ in (10) is asymptotic to $k/R$, and
$$
 \log\det V=\log D+\log\det W=\log t + k\log R+O(1).
 \tag{21}
$$
By (18) and (15), a nonzero projected direction gives $R\ge c\sqrt t/\log t$ eventually, while (17) gives $R=O(\sqrt{t\log t})$. Hence $\log R/\log t\to1/2$. It follows from (1), (16) and (18) that
$$
 g_*=(a+o(1))\sqrt{\log t/t},\qquad
 a=(1+\rho)\sqrt{5+k/2}.
 \tag{22}
$$

## 6. Closing the feedback equation

Let $H_t=\sqrt{t\log t}$ for $t\ge2$. Replacing $b_i$ by $\Delta_i$ in the left side of (10) incurs a relative error tending to zero whenever that side is nonzero, by finiteness and (16). Using (17) and (19)–(22), with the positive part retained, yields
$$
 r_t=\frac{H_t}{t}\left(\left[a-\frac{2R_{t-1}}{kH_t}\right]_+ +o(1)\right)
 \tag{23}
$$
on our probability-one event. The second term inside the bracket is essential. The best action still yields information. Dropping it would change the answer even for two arms.

For clarity take the sum of **conditional** regrets $S_t=\sum_{l\le t}r_l$. By §2 the difference $S_t-R_t=o(H_t)$ almost surely. The sequence $y_t=S_t/H_t$ is bounded by (17). Use $H_{t-1}/H_t=1-1/(2t)+o(1/t)$ in (23). Then
$$
 y_t=y_{t-1}+t^{-1}\left(F(y_{t-1})+o(1)\right),\qquad
 F(y)=[a-2y/k]_+-y/2 .
$$
The unique zero is $y_0'=2ka/(k+4)$. Every secant slope of $F$ lies between $-2/k-1/2$ and $-1/2$. Thus for large $t$,
$$
 |y_t-y_0'|\le (1-1/(2t))|y_{t-1}-y_0'|+o(1/t).
$$
The same contraction argument as in §5 gives convergence. This proves (5) almost surely. Uniform integrability proved in §4 gives convergence in mean as well.

## 7. A single logarithm for pairwise scores

The usual bound on the sum of information over all rounds pays a logarithm even on a fixed gap scale. We instead measure the decrease of a different inverse-matrix trace at each scale. The matrices used in this proof can depend on the true gaps. They are never used by the algorithm.

### Score comparisons

Use the tighter confidence event in §2 with $a=3/2$. Set $H=8(d+5)$. For $t\ge2$, $\log\det V\le d\log t$ and
$$
 B_t-B'_t(3/2)=
 \frac{\log t}{\sqrt{4\log t+\log\det V}+\sqrt{3\log t+\log\det V}}
 \ \ge\ B_t/H .
$$
The last step follows by bounding the denominator by $2\sqrt{(d+4)\log t}$ and $B_t$ by $2\sqrt{(d+4)\log t}$. Hence every linear prediction error on a direction $z$ is at most $(1-1/H)B\|z\|_{V^{-1}}$.

Write $\delta=g_*$ and $D_0=\max\{\delta,\Delta\}$. For either pairwise score we claim
$$
 \Delta_i\le 2g_i,\qquad
 \delta\le C H g_i,\qquad
 g_i\le C H(\Delta_i+\delta).
 \tag{24}
$$
For the raw score put $w_i=\|x_i-x_*\|_{V^{-1}}$. Comparing with $*$ gives $h_i\ge\Delta_i+Bw_i/H$. Comparing $*$ with $i$ gives $h_*\ge-\Delta_i+Bw_i/H$. The triangle inequality gives $|h_i-h_*|\le\Delta_i+2Bw_i$. Combining proves (24). For the capped score the first comparison uses $\Delta_i\le2$. The second is preserved by capping both sides at one before applying the factor $CH\ge1$. For the third use the raw comparison if $h_*<1$ and the cap on $g_i$ otherwise.

If $\delta=0$ there is no regret by (24). In the remaining case all scores are positive. In this case
$$
 s=G/(2J)\le CB^2/D_0 .
 \tag{25}
$$
To see this, take $j\ne *$ attaining the positive maximum defining $h_*$. Then $\delta+\Delta_j\le2B w_j$. Of $j$ and $*$ let $l$ have largest $v_l$, so $D_0\le4Bv_l$. Also $h_*\le 4Bv_l$, $h_j\le h_*+\Delta_j+2Bw_j\le12Bv_l$. By (9), $s\le g_l/I_l\le24 B/v_l$, proving (25).

These arguments also prove the needed conditions when the **separate** score (2) is used and $x_*=0$. In that case $m_*=v_*=0$, $\mu_*=0$ and $\delta=U$. We have $g_i\ge Bv_i$ and $\Delta_i\le g_i+Bv_i$. Also $\delta\le g_i+Bv_i$, and $\delta\ge-\Delta_i+Bv_i/H$ gives the last bound of (24). For $\delta>0$ a maximizer $j$ for $U$ satisfies $\delta+\Delta_j\le2Bv_j$ and $g_j\le2Bv_j$, giving (25).

### A bound in one pair of intervals

Fix $n\ge2$ and deterministic $B_{\max}=1+\sqrt{(d+4)\log n}$. Consider all good, positive-$\delta$ rounds up to $n$ in
$$
 h\le s<2h,\qquad D\le D_0<2D .
 \tag{26}
$$
Here $h,D$ are positive numbers, unrelated to the scores $h_i$. Define $C_i=\Delta_i+D$ and $z_i=x_i/\sqrt{C_i}$. Choose a matrix $P$ of maximum determinant in the convex hull of $z_i z_i^\top$, restricting to the span of the arms. Use the same restriction for $V$. The directional derivative argument in §5 gives $z_i^\top P^{-1}z_i\le r\le d$, or equivalently
$z_i z_i^\top\preceq dP$ by Cauchy–Schwarz. The potential is
$$
 \Phi_t=\operatorname{tr}(P V_t^{-1}) .
$$
It is nonnegative and nonincreasing on **all** rounds. At each included round (9), (24) and $I_i\ge v_i^2/2$ show that
$$
 \Phi_t\le\max_i \frac{v_i^2}{C_i}\le C H/h .
 \tag{27}
$$
If $i$ is played, a rank-one inverse update gives
$$
 \Phi_t-\Phi_{t+1}=
 \frac{x_i^\top V^{-1} P V^{-1}x_i}{1+v_i^2}\ge
 \frac{v_i^4}{2d C_i}\ge\frac{I_i^2}{2d C_i}.
 \tag{28}
$$

Write $q=\sum p_i\Delta_i$. We show that
$$
 q\le C H h^2\sum_i p_i I_i^2/C_i .
 \tag{29}
$$
If $G\ge\Delta/2$, then $D\le D_0\le C H G$ by (24), and $q\le 2G$. Cauchy–Schwarz gives $\sum p_i I_i^2/C_i\ge J^2/(q+D)$, which suffices since $J=G/(2s)\ge G/(4h)$. If $G<\Delta/2$, each supported suboptimal arm has
$s I_i=g_i-G/2\ge \Delta_i/4$ by (9) and (24). Also $D\le C H\Delta$ by (24) averaged over $p$. Thus $I_i^2/C_i\ge \Delta_i/(C H h^2)$ on those arms. This proves (29) in both cases.

Inclusion in (26) with the good event is measurable before the action draw. Combining (28)–(29), taking expectations, and telescoping from the first included round using (27), the expected contribution is at most
$$
 C d H^2 h .
 \tag{30}
$$
There is no charge for switching in and out of an interval. For this fixed matrix even the excluded updates decrease the potential or leave it unchanged.

### Summing the intervals

Cover $D_0\ge\Delta$ by $D=2^j\Delta$, $j=0,1,\ldots$. For fixed $D$ cover $s>0$ by all powers of two $h=2^l$, $l\in\mathbb Z$. By (25) only $h\le C B_{\max}^2/D$ can occur. Summing (30) first over $h$ and then over $D$ costs at most $C d H^2 B_{\max}^2/\Delta$. Failed confidence events cost at most $2\sum_{t\ge2}t^{-3/2}$ in expectation, and the first round costs at most two. This proves (6). The proof also yields $C d(d+5)\log(en)/\Delta$ if the score uses twice the radius (1), since the same good events then allow an absolute constant in place of $H$ in (24).

## 8. How the pairwise rule divides the logarithmic budget

We now prove Theorem 3. In this section $x_i$ are orthogonal unit vectors and $g_i=h_i+f_t$, $f_t=\kappa\log(t)/t$. The constants in the proof may depend on the instance and $\kappa$. In these coordinates $v_i^2=1/(1+N_i)$.

### An integrable bound on the counts

We first show that for some deterministic $C$ and a nonnegative integrable random variable $Z$, simultaneously for all $t\ge2$,
$$
 N_*(t)/t\longrightarrow1\quad\text{almost surely},\qquad
 N_i(t)\le C\log(et)+Z\quad(i\ne *) .
 \tag{31}
$$
On the $a=2$ confidence event, $g_i\ge\Delta_i$. A maximizer $j$ for $U$ has $h_j\le2Bv_j$ by the triangle inequality. Thus the square root of its ratio is at most $\sqrt 2(2B+f_t/v_j)\le C B$ since $v_j\ge1/\sqrt t$. Consequently $r_t\le G\le CB\sqrt J$, also valid when the minimum score is zero. The first block argument in §4, using (12), now gives $N_*\ge t/4$ outside events of probability $O(t^{-2})$. Without requiring any lower bound on $G$, summing the estimate on good rounds with (12) gives $R_n=O(\sqrt n\log n)$ almost surely by §2. In particular $N_*(t)/t\to1$.

Call a round regular if it satisfies that confidence event and $N_*\ge t/4$. On a regular round with positive scores we have
$$
 s\le C\log(et) .
 \tag{32}
$$
Indeed put $v=\max_j v_j$. If $Bv\ge\Delta/8$, take $l$ attaining $v$. The bound $g_l\le2+4Bv+f_t$ follows from confidence. Hence $s\le g_l/I_l\le C B^2$ by $v\ge\Delta/(8B)$. If $Bv<\Delta/8$, then $h_*=0$ since each competitor's comparison with $*$ is at most $-\Delta+4Bv$. Now $s\le f_t/I_*\le 2tf_t$. If a score is zero on a regular round, only $*$ can be chosen and (32) is unnecessary.

For $i\ne *$, triangle inequalities using the same maximizing competitor as in $h_*$ give
$$
 g_i-g_*=h_i-h_*\ge m_*-m_i-B\|x_i-x_*\|_{V^{-1}}
 \ge\Delta_i-2B(v_i+v_*).
$$
On sufficiently late regular rounds, if $N_i\ge C_1\log(et)$ for a large enough fixed $C_1$, this is at least $\Delta/2$. In support, (9) would imply $s I_i\ge\Delta/2$, impossible for sufficiently large $C_1$ by (32) and $I_i\le1/(1+N_i)$. Thus every additional such draw costs an exceptional round. Take $Z$ equal to the number of irregular rounds plus a fixed constant covering the initial segment and rounding. Its expectation is finite. This proves (31).

### Every competitor approaches certification

Almost surely every count diverges. Otherwise on such a path, choose an arm with bounded count. All empirical means are bounded on the path by the strong law for the finitely many individual observation streams. Each score $h_j$ is at least a positive constant times $B$ eventually, using this arm as the competitor for other actions, and the best action as its competitor. Orthogonality is used here, and the best action itself has unbounded count by (31). This would force $J$ bounded below by a positive constant via $G\le C B\sqrt J$ on eventually good rounds, contrary to (12). Hence all $m_i\to\mu_i$ almost surely. By (31),
$$
 B^2/\log t\to5,\qquad Bv_*\to0 .
 \tag{33}
$$
The first limit follows by writing $\log\det V=\sum_i\log(1+N_i)$.

We next prove
$$
 Bv_i\le\Delta_i+o(1)\quad(i\ne *),\qquad h_*\to0 .
 \tag{34}
$$
If $B_t v_{i,t}>\Delta_i+\epsilon$ infinitely often for some fixed $\epsilon>0$, then throughout the preceding half-block for those times, $B_l v_{i,l}\ge\Delta_i+\epsilon/2$ eventually. Indeed the leverage is nonincreasing, and (33) gives $B_l/B_t\to1$ uniformly there. The pairwise comparison with this arm gives $h_*\ge\epsilon/3$ throughout. At the same times every other score is at least $\Delta$ by the eventual confidence events. Hence $G$ is bounded below on a block of length of order $t$. This contradicts the $O(\sqrt t\log t)$ almost sure bound on the sum of $G$ obtained from (12) and $G\le C B\sqrt J$ on eventually good rounds. Applying this argument for a countable sequence of $\epsilon$ proves the first assertion. For the second use
$h_*\le\max\{0,\max_{i\ne *}(-\Delta_i+Bv_i+Bv_*+o(1))\}$.

Define $u_i(t)=N_i(t)/\log t$ for $i\ne *$. The last estimates imply
$$
 5/\Delta_i^2-o(1)\le u_i(t)\le C+o(1),\qquad
 g_i-g_*=\Delta_i+\sqrt{5/u_i(t)}+o(1).
 \tag{35}
$$
For the score expansion, the comparison against $*$ gives the lower bound by orthogonality. For an upper bound on $h_i$ use $h_i\le m_*-m_i+Bv_i+\max_j(m_j-m_*+Bv_j)$, where the last maximum is $o(1)$ by (34).

### Which arm gets the next suboptimal draw?

For $i\ne *$ set
$$
 A_i(t)=\Delta_i u_i(t)+\sqrt{5u_i(t)},\qquad A(t)=\min_{i\ne *}A_i(t).
$$
All these quantities stay in a compact subinterval of $(0,\infty)$ eventually, by (35). We have $I_*\sim1/t$ and $I_i=(1+o(1))/N_i$ on suboptimal actions. Therefore
$$
 \frac{(g_i-g_*)}{(I_i-I_*)\log t}=A_i(t)+o(1),\qquad
 \frac{1}{\lambda\log t}=A(t)+o(1).
 \tag{36}
$$
The information terms on the left are evaluated at round $t$. The hypotheses of (10) hold eventually on positive-score rounds by (34)–(35). Every actual suboptimal draw then has $A_i(t)=A(t)+o(1)$, almost surely. Also, with $P_t=\sum_{i\ne *}p_i(g_i-g_*)$,
$$
 P_t=\left[h_*+\{\kappa-2A(t)+o(1)\}\frac{\log t}{t}\right]_+ .
 \tag{37}
$$
The relation also holds if $g_*=0$ and $\kappa=0$, with both sides zero. All errors above tend to zero along the whole path. The sum of the $P_t$ up to $n$ is $O(\log n)$ almost surely. Indeed (35) bounds each excess score eventually, and (12)'s conditional-count version bounds the sum of the probabilities of suboptimal draws using (31).

On any late round with a suboptimal draw, if $h_*=0$, (37) requires $A(t)\le\kappa/2+o(1)$. If $h_*>0$ some competitor $j$ must have $Bv_j\ge\Delta_j-o(1)$ by (33) and empirical convergence. By (35) its $A_j(t)$ is $10/\Delta_j+o(1)$. In either case the drawn arm has $A_i(t)\le L+o(1)$. A draw increments its normalized count by at most $1/\log t$, and that count is nonincreasing between draws. Since every count diverges, it follows that
$$
 \limsup_{t\to\infty} A_i(t)\le L\qquad(i\ne *) .
 \tag{38}
$$

### The lower constraint on all the arms

Suppose $A(t)\le L-\epsilon$ infinitely often. Choose a small fixed $\eta>0$ such that throughout $t^{1-\eta}\le l<t$ we then have $A(l)\le L-\epsilon/2$. This follows from $u_i(l)\le u_i(t)/(1-\eta)$ for the arm achieving the minimum at $t$, and continuity on the compact interval just established.

If $L=\kappa/2$, (37) implies that $\sum_{t^{1-\eta}\le l<t}P_l$ is at least a positive constant times $(\log t)^2$ for all large such $t$. This is impossible. If $L=10/\Delta$, fix an arm $j$ of minimum positive gap. By (35) and (38), $A_j(t)\to L$ and $u_j(t)\to 5/\Delta^2$. But throughout those intervals (36) precludes any draw of $j$, because $A_j(l)-A(l)$ stays bounded away from zero. Equal counts at the two ends would give $u_j(t)/u_j(\lceil t^{1-\eta}\rceil)\to1-\eta$, again impossible. This proves $\liminf A(t)\ge L$.

Together these results give $A_i(t)\to L$ for every $i\ne *$. The function $u\mapsto\Delta_i u+\sqrt{5u}$ is strictly increasing on $[0,\infty)$ and unbounded. Inverting gives (7)–(8). Convergence in mean follows from (31) by dominated convergence. This completes the proof of Theorem 3.

### A family separating the two logarithmic assertions

Take $K\ge3$, $\mu_*=1/3$, one near competitor of mean $1/3-\xi$ with $0<\xi<1/3$, and all other means zero. The parameter is strictly inside the unit ball. The usual Gaussian change-of-measure program has value
$$
 c^*=\sum_{i\ne *}2/\Delta_i=2/\xi+6(K-2).
$$
Indeed the relevant alternatives preserve the best mean and raise some other mean past it. Moving that coordinate alone by just over $\Delta_i$ is feasible even under the norm bound. This forces at least $2/\Delta_i^2$ samples per unit log time on each arm. These weights suffice against the alternatives preserving the best mean. For the **full** program in [Kirschner et al., (2)](https://arxiv.org/pdf/2011.05944v1#page=5), allow the best mean to move as well. For each $\eta>0$ take weights $\alpha_i=2(1+\eta)/\Delta_i^2$ on competitors and $M\ge 2(1+\eta)/(\eta\Delta^2)$ on the best arm. Any crossing with arm $i$ has Gaussian divergence at least $\Delta_i^2/[2(1/M+1/\alpha_i)]\ge1$ by weighted Cauchy–Schwarz. The best weight costs no regret. Letting $\eta\downarrow0$ proves the stated infimum. One need not attain it at finite best weight.

At $\kappa=0$ the pairwise rule uses $L=10/\xi$. For each far arm, $\Delta_i c_i=L-\sqrt{5c_i}\ge L-\sqrt{15L}$ by $c_i\le 3L$. The near arm contributes $5/\xi$. As $\xi\downarrow0$ with fixed $K$ the ratio of the coefficient in (8) to $c^*$ tends to $(5+10(K-2))/2$. Taking $K$ large makes this arbitrarily large. No additive term depending only on the instance and dimension can fix the first proposed bound, since one can let $n$ tend to infinity on each fixed instance first. This conclusion holds for the unclipped pairwise rule. The finite upper bound for the clipped rule in (6) makes no claim about its exact coefficient.

## 9. Two conventions used in earlier work

### Capping the pairwise gap at one

The expansion in Theorem 3 extends to $g_i=\min\{1,h_i\}+f_t$. Replace (7) by
$$
 \begin{aligned}
 A_i^{\rm cap}(u)&=\min\{u,\Delta_i u+\sqrt{5u}\},\\
 L_{\rm cap}&=\max\{\min(5/\Delta^2,10/\Delta),\kappa/2\},\\
 A_i^{\rm cap}(c_i)&=L_{\rm cap}.
 \end{aligned}
 \tag{39}
$$
Then (8) holds. Here is a check of all the changes in the proof.

* On the confidence event, use $r_t\le 2G$ as in (24). The upper ratio comparison and (32) are unchanged, since capping before adding $f_t$ can only reduce scores. For a well-sampled arm in the proof of (31) we still have $h_i-h_*\ge\Delta/2$. If $h_i<1$ the argument is unchanged. If $h_i\ge1$, use $G\le1+f_t=g_i$, so support requires $s I_i\ge1/2$. This suffices for (31).
* In the proof that all counts diverge, a bounded count would eventually force all scores to be at least one, giving $J\ge c/B^2$ for a fixed $c>0$ and contradicting (12). In the half-block proof of (34) a positive constant lower bound on the scores survives the cap. In (35) replace the second right side by $\min\{1,\Delta_i+\sqrt{5/u_i(t)}\}+o(1)$.
* Accordingly (36)–(38) use $A_i^{\rm cap}(u_i(t))$. Since $h_*\to0$, (37) still uses the raw $h_*$ for all large times. At a competitor's certification threshold $u=5/\Delta_i^2$ the new function has value $\min(5/\Delta_i^2,10/\Delta_i)$, largest at the minimum gap. Each new function is continuous, strictly increasing and unbounded. For $0<\eta<1$ it satisfies $A_i^{\rm cap}(u/(1-\eta))\le A_i^{\rm cap}(u)/(1-\eta)$. Thus the interval argument proving (38) and the matching lower bound goes through with (39). The integrable bound (31) again gives convergence in mean.

The separating family at the end of §8 has the same coefficients at $\kappa=0$ with or without this cap. At the solutions of (7), $c_i\ge5/\Delta_i^2$, hence $\Delta_i+\sqrt{5/c_i}\le2\Delta_i\le2/3$.

### Explicit certification with separate scores

[Kirschner's thesis, §3.3.2 and Theorem 3.3](https://doi.org/10.3929/ethz-b-000494381) modifies the gap for exploitation. Section 3.3.3 already reports empirical over-exploration with the conservative information gain. Its extra factor of one half on all information gains has no effect on the optimizer. In the unit-noise setting of (1) consider the rule that takes the arm of largest lower bound $m_i-Bv_i$ whenever this bound strictly exceeds every other upper bound. Otherwise it uses (2) with $\rho=1$. This version also satisfies (6), improving the two-log dependence in the cited bound for this setting. It is distinct from plain (2).

Indeed on the good event of §7 every certified choice is correct. For an uncertified round the raw scores satisfy
$$
 g_i\ge\Delta_i+B(v_i+v_*)/H,\quad
 g_*\ge-\Delta_i+Bv_i/H,\quad
 |g_i-g_*|\le\Delta_i+2B(v_i+v_*).
$$
The last inequality and the first give $g_*\le C H g_i$. For the other direction use $g_i\le g_*+\Delta_i+2Bv_i$, by direct subtraction, and the second inequality. This proves (24). Let $j\ne *$ have largest upper bound among competitors. Lack of certification implies $m_j+Bv_j\ge m_*-Bv_*$. Thus $\Delta\le\Delta_j\le2B(v_j+v_*)$ and $g_*\le2B(v_j+v_*)$. The larger of $v_j,v_*$ again yields (25), since each of these two scores is at most $2B(v_j+v_*)$ when $j$ is the overall upper maximizer, and if $*$ is that maximizer the direct bound $g_j\le\Delta_j+2B(v_j+v_*)$ suffices. Use (26)–(30) only on the uncertified rounds. This proves the claim.

## 10. Why the location of the actions matters

The primary paper assumes $\operatorname{diam}(\mathcal X)\le1$ in [§1.1](https://arxiv.org/pdf/2011.05944v1#page=4). This condition bounds all gaps under the unit parameter bound, but permits large individual action norms. Here we impose just these two conditions and keep the same ridge estimator and information function. Write $M=\max_i\|x_i\|$. The following result applies to both the raw and capped pairwise scores.

**Theorem 4 (common offset).** With the ordinary radius (1),
$$
 \mathbb E R_n\le
 \frac{C d(d+5)^2}{\Delta}
 \left((d+5)\log(en)+\log(1+M^2)\right).
 \tag{40}
$$
For each integer $n\ge128$ and $0<\Delta\le1/3$ with $n\Delta^2\ge\log(en)$ there is a two-action instance in dimension two with $\log(1+M^2)$ of order $n\Delta^2$ and
$$
 \mathbb E R_n\ge 3n\Delta/128 .
 \tag{41}
$$
Thus the scale term in (40) is necessary up to constants already in dimension two. In particular at fixed gap there is no uniform bound of either proposed form for this score over unit-diameter instances with radius (1). This is a family of instances indexed by horizon. On any one fixed set (40) is logarithmic in $n$.

One can instead change **only the radius** after the first observation. Keep the first action drawn by the rule and for $t\ge2$ use
$$
 \widetilde B_t=
 2\left(1+\sqrt{10\log t}+
       \sqrt{10\log t+\log(\det V_t/\det V_2)}\right).
 \tag{42}
$$
Then on the same class
$$
 \mathbb E R_n\le C d(d+5)\log(en)/\Delta .
 \tag{43}
$$

### A confidence bound after one action

Regardless of the first choice, $v_{i,t}\le2$ for all $t\ge2$. Indeed $\|x_{A_1}\|_{V_2^{-1}}\le1$ and the distance from this arm to any other is at most one. Hence $I_{i,t}\ge v_{i,t}^2/5$ and
$$
 0\le L_t=\log(\det V_t/\det V_2)\le d\log(1+4(t-2))\le3d\log t.
$$
To see the last determinant bound, conjugate by $V_2^{-1/2}$ and use the squared norm bound four term by term. Conditional on the first observation and action, the Gaussian mixture calculation of §2 for rounds $2$ through $t-1$, now with mixing covariance $V_2^{-1}$, bounds the norm in $V_t^{-1}$ of the remaining noise sum by $\sqrt{10\log t+L_t}$ except with probability $t^{-5}$. The first noise term has norm at most $|\epsilon_1|$, bounded by $\sqrt{10\log t}$ except with probability $2t^{-5}$. Thus
$$
 \|\widehat\theta_t-\theta\|_{V_t}\le\widetilde B_t/2
 \tag{44}
$$
except with probability $3t^{-5}$. The contribution of ridge bias is at most one as before.

For (42) use the proof of §7 on (44) with $H=2$. The change from $v_i\le1$ to $v_i\le2$ changes the constants in (25), (27) and (28) by absolute factors only. In (28) the denominator is at most five. The first round costs at most one and $\max_{2\le t\le n}\widetilde B_t^2\le C(d+5)\log(en)$. This proves (43).

For (1) put $D_t=\log\det V_t$. If $D_t\le256(d+5)\log t$, the confidence bound using $a=3/2$ leaves relative slack at least $1/(C(d+5))$ by the same square-root subtraction as in §7. If $D_t>256(d+5)\log t$, (44) gives at least a factor of two of slack. Indeed
$$
 \widetilde B_t/2\le
 1+(\sqrt{10}+\sqrt{10+3d})\sqrt{\log t}\le8\sqrt{(d+5)\log t}< B_t/2 .
$$
Exclude the union of the two failure events, which has summable probability. Since $D_t\le\log(1+M^2)+3d\log t$, the same summation as in §7 yields (40).

### A lower bound for the unmodified radius

Set $A=\exp(2048 n\Delta^2)$ and choose
$$
 x_*=(A,1/2),\qquad x_1=(A,-1/2),\qquad \theta=(0,\Delta).
$$
The two actions span the plane and have distance exactly one. The parameter is even in the square $[-1/3,1/3]^2$ of diameter less than one. The Gaussian learning cost $c^*$ is bounded by $8/\Delta$, since weights $8/\Delta^2$ on **both** arms suffice. At a crossing at least one mean must change by $\Delta/2$ or more.

With probability at least $3/4$, (44) holds simultaneously for $2\le t\le n$, since $3\sum_{t\ge2} t^{-5}\le 3(1/32+1/64)<1/4$. Work on this event. For $w=\|x_*-x_1\|_{V_t^{-1}}$, Cauchy–Schwarz gives $w\ge 1/\sqrt{1+(t-1)/4}\ge 1/\sqrt n$ by the second diagonal entry of $V_t$. Since $d=2$, $\widetilde B_t/2\le 9\sqrt{\log t}$. We get
$$
 |m_*-m_1|\le\Delta+9w\sqrt{\log t}\le10w\Delta\sqrt n,\qquad
 B_t\ge\sqrt{\log(1+A^2)}\ge64\Delta\sqrt n.
$$
The raw pairwise scores are $B_t w\pm(m_*-m_1)$, both strictly positive, with ratio of larger to smaller at most $74/54<3/2$. Capping at one cannot increase this ratio, since $\min(1,b)/\min(1,a)\le b/a$ for $0<a\le b$.

Consider any round $t>n/2$ with $N_1<n/32$. The two-dimensional inverse gives
$$
 \frac{v_1^2}{v_*^2}
 =\frac{A^2+1/4+A^2 N_*}{A^2+1/4+A^2 N_1}
 \ge\frac{15n/32}{5/4+n/32}> 10 .
$$
In this regime $v_1^2\le1+1/N_*\le2$. Indeed drop all previous pulls of arm $1$ in $V_t$, and decompose $x_1$ along $x_*$ and perpendicular to it. The perpendicular component has norm at most one and the parallel component has norm at most $\|x_*\|$. Thus $I_1/I_*>10/3$ by $\log(1+u)\ge u/(1+u)$. If the worse arm has larger score, the unconstrained probability in §3 exceeds $2-2/(10/3-1)>1$. Otherwise it is preferred directly. It follows that arm $1$ is played with probability one until its count reaches at least $n/32$ in this half, if it had not already done so. This proves (41).

The first sample already informs the direction common to both actions. In (1) its large determinant increment keeps entering the radius. In (42) this increment is replaced by a scalar Gaussian tail bound. This is why an apparently innocuous choice of radius changes the uniform conclusion.

## 11. Scope

The results concern finite action sets and fresh Gaussian reward noise. Sections 1–9 assume bounded action norms after the opening counterexample. Section 10 instead bounds the diameter. The primary paper [discusses removing the regime switch](https://arxiv.org/pdf/2011.05944v1#page=14) and, in §5, [other information gains](https://arxiv.org/pdf/2011.05944v1#page=37). The catalogue asks a more specific question. This analysis of the log information gain does not resolve every information design or the contextual case. The logarithmic upper bound has polynomial dimension dependence. We have not optimized that power. The exact coefficient for the pairwise rule on an arbitrary nonorthogonal set also remains open here.

The arguments are proposed mathematical results. Formal checks cover finite components described separately. Human review and priority are pending.
