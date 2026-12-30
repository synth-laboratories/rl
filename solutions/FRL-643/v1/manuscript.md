# Hard planning with two steps of memory and the cost of hiding a mode

## 1. Two different obstacles

Knowing the dynamics can leave a hard optimization problem. Knowing even the exact list of two scalar modes can leave a hard prediction problem. The two mechanisms give separate negative answers to the proposed uniform guarantee.

Use full state observations before each command, fresh independent standard Gaussian noise in every state coordinate, initial state zero and cost $\|x\|^2+\|u\|^2$ at times $0,\ldots,T-1$. A controller can use private randomness. We compare expected total cost to the minimum expected total cost for a causal controller given the plant, and in the switching problem given the mode path. The latter comparator still has no foresight of the noises. This choice matters. The question does not specify a comparator or the information given to it. We give comparisons to stationary costs as well.

**Theorem 1 (planning).** There is a family of time-homogeneous bilinear systems of dimension proportional to $n$, with sparse rational coefficients from a fixed finite set and a zero-input stabilizer, for which the following holds. Even when the plant is known, a polynomial-time controller with a uniform expected regret bound
$$
 P(n)T^{1-\delta},\qquad \delta>0,
 \tag{1}
$$
for any fixed polynomial $P$, would imply $\mathrm{NP}=\mathrm{RP}$ in the bit model of Section 4. So would a sufficiently small fixed positive constant times $nT$ on all these instances for all sufficiently large polynomial horizons. In particular fixed polylogarithmic losses in the proposed square-root guarantee do not rescue it.

The linear state map at input $u$ is $F(u)=A+\sum_j u_j N_j$. **Every product $F(u)F(v)$ is zero**. The coefficient operators have dimension-independent bounds. We can even impose $\|A\|\le1/2$ and bound the input and tensor operators by one. The same hardness holds for three charged stages per reset episode and for the stationary average benchmark on a single long trajectory. The stationary competitor can be taken from an explicit class of simple feedback rules. It is the selection of their constants that is hard. Sections 2–4 prove this result.

**Theorem 2 (a switching phase transition).** Fix $a>0$. Consider the scalar problem
$$
 x_{t+1}=a x_t+\sigma_t u_t+w_{t+1},\qquad \sigma_t\in\{-1,1\}.
 \tag{2}
$$
The learner knows $a$ and the two possible input gains. It never receives the signs. The path is fixed in advance and has at most $S$ changes. Write $\mathcal R(T,S)$ for the infimum over controllers of the supremum expected regret over these paths. For $T\ge3$ and $1\le S\le T-1$, up to positive constants depending only on $a$, the answer is
$$
\begin{aligned}
 0<a<1:\quad &S\log(eT/S),\\
 a=1:\quad &S^2+S\log(eT/S),\\
 a>1:\quad &\min\{a^{2T},\ B^2[1+\log_+(T/B^2)]\},\\
 & B=(2a-1)^S .
\end{aligned}
 \tag{3}
$$
Here $\log_+(v)=\max(0,\log v)$. With no changes and an unknown initial sign the answer is of constant order for all three regimes. The lower bounds allow unlimited computation. The upper bounds use $T,S$, polynomially many real operations and, in the critical case, independent standard normal and uniform random draws. Constants can deteriorate as $a$ approaches one. We make no uniform claim in that limit.

For example with $a=2$ and $S$ near $\log T/\log 9$, regret is already of order $T$ with a two-element dictionary. With $a=1$ even $S$ near $\sqrt T$ suffices. Each mode is controllable in one step. The lower bounds continue to hold if the learner is given less information about the modes. The matching upper bounds in (3) are specific to (2).

The long-horizon logarithm has an operational explanation. When the controller expects few changes it cannot treat every noisy residual as a reversal. A single reversal can cause a large error before the controller can reliably react. Further reversals can amplify **that same error**. Section 6 quantifies this effect, including a price for tuning to too few switches. Sections 7–9 give the matching controllers. Section 10 discusses related work.

These results concern dynamic control. The bilinear result uses a nonlinear feedback benchmark. The switching result uses a comparator that can apply the right sign at every time. Restricting the first comparator to linear state feedback or requiring the second to act under the learner's own uncertainty gives different questions.

## 2. A noisy continuous control problem on a graph

Take a simple graph $G$ on $n$ vertices with degrees between one and three. Write $j\sim i$ for its neighbors and $d_i$ for their number. Both orientations of an edge are used. We will use the constant gap for maximum cut on these graphs from [Alimonti and Kann, as stated in Theorem 5.1 here](https://www.cis.upenn.edu/~sanjeev/papers/journal_dir_multicut.pdf#page=24).

The state consists of $h_i,y_i,o_i$ at the vertices and $o_{ij}$ on directed edges. Use commands $p_i,q_i$ at vertices. Fix $c=16$ and a sufficiently small **constant** rational $0<\lambda\le1$. Suppress time subscripts and use a superscript $+$ for the next state. Each $\xi$ below denotes its own independent standard Gaussian coordinate.
$$
\begin{aligned}
 h_i^+ &=\xi_i^h,\qquad y_i^+=p_i+\xi_i^y,\\
 o_i^+ &=c h_i-q_i y_i+\xi_i^o,\\
 o_{ij}^+&=\lambda(c h_i+q_i y_j)+\xi_{ij}^o .
\end{aligned}
 \tag{4}
$$
The $o$ coordinates are charged, observed and never used by the plant. This proves the zero-product assertion. The linear operators have norm at most $2c$ and one respectively. Even viewed as a linear operator on all tensor entries $u\otimes x$, the bilinear part has norm at most one, since each used product occupies a distinct entry. With zero input, after two steps the state law is independent of the start and has second moment $O(n)$.

A command $p$ is chosen before the independent pair $h^+,y^+-p$ is drawn. At the next decision the relevant minimization is, row by row,
$$
 \min_q\left[q^2+(c h_i-q y_i)^2+
 \ell\sum_{j\sim i}(c h_i+q y_j)^2\right],
 \qquad \ell=\lambda^2.
$$
Define $U_i=\sum_{j\sim i}y_j$, $V_i=\sum_{j\sim i}y_j^2$ and $D_i=1+y_i^2$. The unique optimizer is
$$
 q_i^*=c h_i\frac{y_i-\ell U_i}{D_i+\ell V_i}.
 \tag{5}
$$
Completing the square leaves $(D_i+\ell V_i)(q_i-q_i^*)^2$ above the minimum. Taking expectations yields the following charge for $p$ in addition to the unit variances of the new state coordinates:
$$
\begin{aligned}
 F(p)&=2\|p\|^2+c^2\sum_i\mathbb E R_i(Y),\qquad Y\sim N(p,I),\\
 R_i(y)&=1+\ell d_i-\frac{(y_i-\ell U_i)^2}{D_i+\ell V_i}.
\end{aligned}
 \tag{6}
$$
The first two copies of $\|p\|^2$ are its direct cost and its contribution to the next $y$ cost. Here $0\le R_i\le 1+\ell d_i$ by minimization and the feasible command zero.

Let $d$ be the state dimension and $F_*=\min_p F(p)$, attained by continuity and coercivity. The finite-horizon optimal cost for $T\ge3$ is
$$
 d(T-1)+(T-2)F_*.
 \tag{7}
$$
Indeed each $p_s$, $0\le s\le T-3$, is paired with $q_{s+1}$ and the outputs at $s+2$. Conditional on the data at $s$, the next $h,y$ have precisely the law used in (6), even when future commands observe the whole trajectory. The $q$ cost at time zero is avoidable, as are both commands at the last time and $p_{T-2}$. Thus every controller has expected regret at least
$$
 \sum_{s=0}^{T-3}\mathbb E [F(p_s)-F_*].
 \tag{8}
$$
Constant minimizing $p$ on these slots and (5) on the paired slots give equality at zero regret. The optimal stationary average is $d+F_*$ by (7) and the same stationary choice continued indefinitely. Comparing to $T(d+F_*)$ loses at most $d+2F_*=O(n)$ in (8). With resets every three stages the same charge applies once per episode.

**A strict contraction at zero input.** The large coefficient $c$ is only a convenience. Replicate the $h,q,o$ rows including the directed edges $4096$ times, retaining a single $p,y$ per vertex. Each copy has its own fresh noises and its own second command. Replace $c$ in (4) by $1/4$. Each column of the linear state operator has norm at most $1/2$ with disjoint supports, and the tensor entries used by different copies remain distinct because the $q$ commands are separate. The first command operator still has norm one. Conditional minimization over all the second commands separates even if the policy sees every copy. Their expected residual coefficients add to $4096/16=256=c^2$. Thus (6)–(8) hold unchanged with the new state dimension, still $O(n)$. For the stationary upper comparison use (5) with coefficient $1/4$ in each copy. This establishes hardness for a contractive zero-input dynamics matrix.

This construction uses the information pattern. A controller cannot coordinate $p_s$ with the next innovation. It **can** and should coordinate $q_{s+1}$ with that innovation. Formula (5) already gives it this full advantage.

## 3. How a cut appears after Gaussian smoothing

Let $\operatorname{cut}(p)$ count edges with different signs, using positive sign at zero. Let $C_*$ denote the maximum cut. We prove that with constants $b_0>0$ and $C<\infty$ independent of $\ell\in(0,1]$ and of $G$,
$$
 F(p)-F_* \ \ge\
 b_0\ell(C_*-\operatorname{cut}(p))- C n\ell^2 .
 \tag{9}
$$
The remainder can be made smaller than a fixed fraction of the gap by choosing $\ell$ once.

**Two preferred magnitudes.** At zero coupling the scalar objective is
$$
 \phi(s)=2s+c^2\int_0^\infty
 \frac{e^{-t}}{\sqrt{1+2t}}\exp\!\left(-\frac{ts}{1+2t}\right)dt,\qquad s=p_i^2 .
$$
This follows by writing $(1+Y_i^2)^{-1}$ as the integral of $e^{-t(1+Y_i^2)}$ and completing a Gaussian square. Differentiation under the integral is justified by the integrable weight and $0\le t/(1+2t)<1/2$. The second derivative is positive. The first derivative at zero is negative since the contribution subtracted from two on $[1/2,1]$ alone is at least $c^2/(8e\sqrt3)>2$. The derivative tends to two. Thus the unique minimizing squared magnitude $r^2$ is strictly positive. It is independent of the graph.

We may confine all coordinates to $[-D,D]$ for a fixed $D>r$. Replacing an outside coordinate by its original sign times $r$ changes at most four residual rows. Their total increase is at most $16c^2$. Choose $2(D^2-r^2)>16c^2$. Every replacement decreases the objective and preserves the cut. On this box the minimum of $\phi''$ on $[0,D^2]$ is positive. Taylor's formula and $|p_i^2-r^2|\ge r\,||p_i|-r|$ imply
$$
 \sum_i\phi(p_i^2)\ge n\phi(r^2)+c_0\sum_i (|p_i|-r)^2
 \tag{10}
$$
for a constant $c_0>0$.

**The first interaction.** For a fixed row abbreviate $y_i,D_i,U_i,V_i$ by $y,D',U,V$ in the next identity:
$$
\begin{aligned}
 R_i &=\frac1{D'}+\ell\left(d_i+\frac{2yU}{D'}+
 \frac{y^2V}{D'^2}\right)-\ell^2 E_i,\\
 E_i&=\frac{(D'U+yV)^2}{D'^2(D'+\ell V)} .
\end{aligned}
 \tag{11}
$$
The expectations of $E_i$ are bounded uniformly on the box. For example $E_i\le 2U^2+2V^2$ and there are at most three neighbors. The coefficient of $\ell$ in $F$ is
$$
 L(p)=c^2\sum_i\left[d_i+
 2m(p_i)\sum_{j\sim i}p_j+
 v(p_i)\sum_{j\sim i}(1+p_j^2)\right],
 \tag{12}
$$
where for $Y\sim N(t,1)$ we use $m(t)=\mathbb E[Y/(1+Y^2)]$ and $v(t)=\mathbb E[Y^2/(1+Y^2)^2]$. This uses independence and the absence of loops. The functions $m,v$ are odd and even respectively. Also $m(r)>0$ by pairing the densities at $y$ and $-y$ for $y>0$. Both integrands have bounded first derivatives, so bounded degree implies
$$
 |L(p)-L(p')|\le C_1\sum_i|p_i-p'_i|
$$
throughout the box with $C_1$ independent of $n$.

Set $p'_i=r\operatorname{sign}(p_i)$. Every cut edge decreases $L(p')$ by $b_0=8c^2 r m(r)$ relative to all signs equal, including both orientations. The error from replacing $p$ by $p'$ in $\ell L$ is absorbed into (10) at a loss of at most $n\ell^2 C_1^2/(4c_0)$. Consequently
$$
 F(p)\ge n\phi(r^2)+\ell L(p')- C n\ell^2.
$$
On a maximum cut with magnitudes $r$, the reverse upper estimate with zero remainder follows from $E_i\ge0$. This proves (9), including the original unbounded action space.

The perturbation in (11) is a perturbation of the already optimized feedback loss. Optimizing after dropping the noise, or forcing the second action to be independent of the observation, would give a different objective.

## 4. Turning an online controller into a cut algorithm

Use the constant-gap promise that the maximum cut is at least $\gamma |E|$ or at most $(1-\eta)\gamma|E|$ for fixed positive $\gamma,\eta$. We use the NP-hard promise version cited at the start of Section 2. Choose a rational threshold fraction $\beta$ strictly between the two. As $|E|\ge n/2$, some fixed $\Delta>0$ separates every cut below $\beta|E|$ in a yes instance from its optimum by at least $\Delta n$. Choose rational $\lambda>0$ small enough in (9) to give a penalty $\kappa n>0$ for each such cut. All the constants are chosen before varying $n$.

Run the putative controller and accept if any of the $p_s$ in (8) gives a cut of size at least $\beta |E|$. A no instance can never be accepted. On a yes instance, (8) bounds the probability of missing all such cuts by
$$
 \frac{\text{expected regret}}{\kappa n(T-2)} .
 \tag{13}
$$
Indeed (8) bounds an **expected sum of nonnegative gaps**. It does not assert a pathwise lower bound on realized cost minus its comparator. A sufficiently large polynomial horizon in (1), or a sufficiently small fixed coefficient of $nT$, makes (13) at most $1/4$. For a stationary average comparison add $O(n)$ to the numerator. For resets replace $T-2$ by the number of three-stage episodes. The chosen polynomial and the fixed rational constants can be hardwired. This is a one-sided randomized decider on the image of the gap reduction, giving $\mathrm{NP}\subseteq\mathrm{RP}$.

**Computation convention.** Here are details behind the simulation in this implication. Use a probabilistic Turing controller with fair coins and a polynomial clock. It issues rational actions with explicit binary numerators and denominators. It sees each state by requesting coordinates to any polynomial number $b$ of fractional bits, with answers $\lfloor 2^b x_i\rfloor$. We bound the requested precision itself by the clock, with a timeout and a default action on overly long answers. This permits adaptive refinement. Polynomial clocks may depend on the instance size and horizon. The theorem does not equate a unit-cost oracle for arbitrary real functions with such a machine.

Couple to an exact run. Let $P\ge 1$ bound the clock, bit lengths, precisions, dimension and horizon for the chosen input, enlarged by a fixed polynomial if needed. Only $P^2$ independent scalar normal draws are needed. Except with probability below $1/100$, all are of magnitude at most $10(P+1)$. On this event all coordinates have polynomial bit length to the left of the point by (4), since every magnitude of a command is at most $2^P$. If actions so far agree and the innovations are approximated within $2^{-K}$, then the error in each state coordinate is at most
$$
 (2+c+2^P)2^{-K}
$$
by direct substitution in (4). There is no accumulation over the trajectory. Start at the exact zero state. Before each new state is drawn, conditional on the true past every coordinate has a normal density with variance one and arbitrary mean. The chance it lies within $\epsilon\le 2^{-P-1}$ of the grid $2^{-P}\mathbb Z$ is at most $C 2^P\epsilon$, uniformly in that mean. To see this, the sum of the density suprema on the grid intervals times their width is bounded by the integral plus twice the width times the maximum density, by unimodality. Every coarser requested grid is contained in this grid. Taking $K=10(P+10)^2$ and a union bound gives failure probability below $1/100$. Until a first discrepancy, all adaptive answers therefore agree outside the exceptional events.

For completeness the noise simulation can use a common uniform variable per draw. On $[-10(P+1),10(P+1)]$ consider the dyadic mesh of step $2^{-K}$. Locate the normal quantile by binary search using $4K$ uniform bits and absolute cdf error at most $2^{-4K}$. Failure of a comparison is contained in the union of intervals of radius $2^{1-4K}$ about the cdf values of **all** mesh points. Even summed over all coordinates this costs less than $1/100$. The endpoints handle the Gaussian tails above. There is no need to enumerate the mesh. Each comparison takes polynomial time. For example integrate the Taylor polynomial for $\exp(-t^2/2)$ from zero, using the factorial remainder on this polynomial range and a polynomial number of terms. The normalizing constant can be computed by the convergent arctangent series at $1/5,1/239$ using Machin's identity and rational bisection for the square root. All simulated arithmetic in (4) can then be rational. Truncation or timeout never creates a false yes because every reported cut is checked. This proves the needed success probability with polynomially many bits and operations.

There is also a direct implication for any exact-real computation convention. A controller as above gives a randomized cut algorithm in **that same convention** by running (4) and checking signs. The complexity collapse just proved uses the specified bit convention.

## 5. Switching, tracking and the cost of a late change

We now prove (3). All constants in the rest of the proof may depend on the fixed $a$. Write $R_\sigma$ for expected regret on a fixed path. Define
$$
 P_T=0,\quad P_t=1+\frac{a^2P_{t+1}}{1+P_{t+1}},\quad
 k_t=\frac{aP_{t+1}}{1+P_{t+1}}.
$$
Write $P$ for the positive fixed point of this recursion, $k=aP/(1+P)$, $\alpha=a-k<1$ and $g=a+k$. By completing squares,
$$
 R_\sigma=\sum_{t<T}(1+P_{t+1})\mathbb E(u_t+k_t\sigma_t x_t)^2 .
 \tag{14}
$$
The known-path optimum is $\sum_{t<T}P_{t+1}=TP-O(1)$, independent of the signs. Indeed $P^2=1+a^2P$, and the iterates from zero increase to $P$. The derivative at $P$ is $\alpha^2<1$, giving geometric convergence. More directly, subtracting the recursion from the fixed point gives a factor at most $a^2/(1+P)<1$ at every step.

For convenience put $e_t=u_t+k\sigma_t x_t$. We will use
$$
\begin{aligned}
 R_\sigma &\le C\left(1+\sum_{t<T}\mathbb E e_t^2\right),\\
 \sum_{t<T}\mathbb E e_t^2+\max_{0\le t\le T}\mathbb E x_t^2
 &\le C(1+R_\sigma).
\end{aligned}
 \tag{15}
$$
For the first inequality use the fixed point square identity with terminal charge $P\mathbb E x_T^2$, which can be discarded for an upper bound. For the second, the dynamics with residual $u_t+k_t\sigma_t x_t$ have multiplier $a-k_t$, bounded by a fixed number below one except for a fixed number of final steps. Convolution and the triangle inequality in mean square give $\max_t\|x_t\|_{L^2}\le C(1+\sqrt{R_\sigma})$. Now use $\sum_{t<T}(k_t-k)^2\le C$. Thus both the stationary average and the finite benchmark have the same growing regret orders.

### Basic lower bounds

With a uniform random constant sign, either $\mathbb E u_0^2$ is bounded below by a small positive constant or the observation $x_1$ leaves a positive risk at time one. To see this condition on the learner's coins with $|u_0|\le1$, an event of probability at least $1/2$ if $\mathbb E u_0^2\le1/2$. Both normal densities are bounded below on $[1,2]$ and $k_1\ge a/2$. Integrating the two squared errors in (14) proves a positive lower bound. This also handles bounded exceptional horizons below.

Following the cancellation idea in [Minasyan et al., Theorem F.3](https://arxiv.org/pdf/2202.07890v1#page=65), take independent fair signs on the first $S+1$ slots, then hold the last one fixed. At each of these slots the current sign is independent of the state and command, so the expected squared error in (14) is at least $k_t^2\mathbb E x_t^2$ and
$$
 \mathbb E x_{t+1}^2=a^2\mathbb E x_t^2+\mathbb E u_t^2+1 .
$$
In particular we have a lower bound of order $S$ for all $a$, and of order $S^2$ when $a=1$, using $1\le t\le\min(S,T-2)$. Averaging only uses paths with at most $S$ switches.

### A change can cost a logarithm

Here is a bound of order $S\log(eT/S)$ for all $a$. Take $S$ disjoint successive blocks of length $m=\lfloor (T-2)/S\rfloor$ in the slots $1,\ldots,T-2$. If $m$ is bounded, the previous lower bound suffices. Start with a fixed sign at zero. In each block retain the incoming sign or change it once, extending the already fixed prefix. Decisions about which deterministic extension to use can depend on the law of the controller and on the prefix, with no access to realized data. We show that some extension costs at least $c\log m$ in the squared errors of (14) in that block.

Denote the incoming sign by $s$. Under no change write $e_i^+=u_i+k_i s x_i$. If the sum of the expected squares is at least $\log m$, take this extension. Otherwise take a consecutive window of length $l=\lceil\log m\rceil$ with
$$
 \mathbb E_+\sum_{\text{window}}(e_i^+)^2\le 2l\log(m)/m
$$
by disjoint averaging. Reverse the sign from its first slot. Stop the window at the first command bringing the sum of command squares to at least $d\log m$ or at its last command, whichever comes first. Here $d>0$ is a sufficiently small fixed constant. The stopped record includes this last command and excludes its response. Up to the stop the alternative law has likelihood ratio relative to no change given by the product of the Gaussian shift ratios on the preceding responses. In particular its second moment under no change is at most
$$
 \exp(4d\log m).
$$
Indeed the conditional mean shifts are $-2s u_i$. Squaring the likelihood ratio gives the exponential martingale for twice the shifts times the exponential of the sum of squared shifts. The decision to include each response precedes that response, and the included energy is bounded. The same argument applies at a deterministic end with the final response excluded.

By Cauchy–Schwarz and Markov's inequality the alternative has stopped sum of $(e_i^+)^2$ at most $d\log(m)/4$ with probability $1-o(1)$ if $4d<1$. Independently of this estimate, the **unstopped** window has sum of $x_i^2$ at least $c_1 l$ with probability $1-o(1)$ under the alternative. Each fresh state, conditionally on the past through the preceding command, has a normal law of variance one. The conditional chance of $|x_i|\ge 1/2$ is uniformly positive. Iterating the conditional exponential bound on the negative of the indicator sum gives the assertion.

On the intersection, if the energy target is hit, $2u_i=e_i^++e_i^-$ with $e_i^-=u_i-k_i s x_i$ gives a lower bound of order $d\log m$ on the stopped sum of $(e_i^-)^2$. If it is missed, the whole window is present and $2k_i s x_i=e_i^+-e_i^-$ gives the same conclusion for sufficiently small $d$. This proves the block assertion. Concatenating the selected extensions and filling the unused slots with the final sign proves the logarithmic lower bound. All changes are oblivious.

## 6. Why the exponential base is $2a-1$

Assume $a>1$, put $b=2a-1$ and recall $B=b^S$. We first give a bound at an arbitrary node in the path tree. Suppose a deterministic prefix ends just before time $j$, with a previous sign specified. Let $Z$ be any variable measurable by then, including $x_j$, with $|Z|\le1$. If the prefix is empty we may specify a fictitious previous sign. For a continuation $p$ of length $i$ let
$$
 m(p)=\mathbb E_p[Z x_{j+i}].
$$
We use the two-child version of the random-sign cancellation from Section 5. Causality and fresh mean-zero noise give the identity:
$$
 m(p\,\text{stay})+m(p\,\text{flip})=2a\,m(p).
 \tag{16}
$$
This holds for randomized controllers. Expectations on the two branches share the same parent distribution.

Expand (16) until the $s$-th further flip or depth $N$, whichever comes first. Each leaf at depth $i$ has weight $(2a)^{-i}$. Leaves stopping on flips have total weight at most $b^{-s}$, since the sum of weights for one flip after zero or more stays is $\sum_{i\ge1}(2a)^{-i}=1/b$. Leaves stopping on depth have total weight at most $a^{-N}$. Equivalently use induction with the two budgets, starting with bound one when either is zero. Some deterministic continuation with at most $s$ changes therefore has a time through $j+N$ with
$$
 \mathbb E x_t^2\ge
 \frac{|m(\varnothing)|^2}{(b^{-s}+a^{-N})^2}.
 \tag{17}
$$
This works at $s=0$ by simply using the root. Extend that continuation constantly. At $j=1$ choose an arbitrary first sign, $Z=\operatorname{sign}(x_1)$, $s=S$ and $N=T-1$. The conditional mean absolute value of a unit-variance normal is bounded below. By (15) and the positive constant lower bound we obtain
$$
 \sup_\sigma R_\sigma\gtrsim\min(B^2,a^{2T}).
 \tag{18}
$$

### Transferring a costly state to the root

There is a stronger bound when the no-change regret is small. Write $R_+$ for regret on the all-positive path and
$$
 L=\log(T/(1+R_+)).
$$
For $L$ larger than a fixed constant, and $T\ge C_a(S+1)$ with $C_a$ sufficiently large, we claim
$$
 \sup_\sigma R_\sigma\gtrsim B^2 L,\qquad S\ge1.
 \tag{19}
$$
The displayed supremum is over paths with at most $S$ changes. We give the proof since a sum of a startup lower bound and a change-detection lower bound would miss this product.

Take $n$ maximal with $g^{2n}\le\epsilon L$ for a sufficiently small fixed $\epsilon>0$. Increase the lower cutoff on $L$ so $n\ge1$. Here $g=a+k>1$. Under the positive law, $e_i=u_i+k x_i$. By (15), convolution in $x_{i+1}=\alpha x_i+e_i+w_{i+1}$ gives $\sum_i\mathbb E_+x_i^2\le C(T+R_+)$. Averaging over start slots in $[1,T/2]$ gives a deterministic $\tau$ with both
$$
 \mathbb E_+ x_\tau^2\le C,\qquad
 \mathbb E_+\sum_{i=\tau}^{\tau+n-1}e_i^2\le C n e^{-L}.
$$
For example use four times the respective average bounds. The window fits since $n=O_a(1+\log L)$.

Flip at $\tau$. The state at $\tau$ has its old law, and in this window $x_{i+1}=g x_i-e_i+w_{i+1}$ with $e_i$ still defined by the **positive** sign. Stop as in Section 5 with command energy target $d L$, taking $0<4d<1$. The same second-moment calculation shows that under the flipped law the stopped sum of $e_i^2$ is at most $\zeta^2$ with probability $1-o(1)$ as $L$ grows, for any fixed $\zeta>0$.

Use the actual fresh noises on the whole window under this law. With probability at least $3/4$ we have
$$
\begin{aligned}
 |x_\tau|+\sum_{j=1}^n g^{-j}|w_{\tau+j}|&\le D,\\
 \left|x_\tau+\sum_{j=1}^n g^{-j}w_{\tau+j}\right|&\ge c_2 .
\end{aligned}
$$
Choose $D$ large by the first moment bound and $c_2>0$ small by the bounded density from the fresh innovation at $\tau$. This choice is uniform in $n,\epsilon$. On the intersection with the small stopped error event, through the stopping command we have
$$
 |x_{\tau+i}|\le g^i(D+C_g\zeta).
$$
This follows by unrolling the recursion and Cauchy–Schwarz. Therefore the sum of command squares through that command is at most $2\zeta^2+C_{g,k}(D+C_g\zeta)^2g^{2n}$. Choose $\zeta$ so $C_g\zeta<c_2/2$, then $\epsilon$ sufficiently small. For large $L$ this is less than $dL$, so the energy threshold was never hit. The full recursion gives $|x_{\tau+n}|\ge c_2g^n/2$ on an event of probability at least $1/2$.

Apply (17) at $j=\tau+n$ with $Z=\operatorname{sign}(x_j)$, $s=S-1$, and $N=T-j$. We have $|m(\varnothing)|\gtrsim\sqrt L$ and $a^{-N}\le b^{-(S-1)}$ by the horizon condition. This proves (19) by (15).

If $T/B^2$ is bounded above by a fixed constant, (18) suffices. For a sufficiently large ratio put $L_0=\log(T/B^2)$. Either $R_+\ge B^2 L_0$, or $L\ge L_0-\log(1+L_0)\ge L_0/2$ and (19) applies. This finishes the unstable lower bound. It also gives a tuning obstruction. A controller with bounded no-change regret pays at least order $B^2\log T$ when $T$ is large and $T\ge C_a(S+1)$. Taking $S$ close to $\log T/(2\log b)$ shows that one such controller cannot attain (3) simultaneously for all budgets with a constant factor.

## 7. A fixed sign and the stable case

We use (15) for the upper bounds. An incorrect sign under the stationary feedback costs $4k^2 x_t^2$ in squared error. A correct sign costs zero.

**No change, any $a$.** Use [Rantzer’s fixed-sign test](https://proceedings.mlr.press/v144/rantzer21a/rantzer21a.pdf#page=6), here maximum likelihood on all past responses, breaking ties in favor of the positive sign, and take $u_t=-k\widehat\sigma_t x_t$. For either true sign the expectation of $x_t^2$ on a mistake is bounded by the integral of $x_t^2$ against the geometric mean of the two history densities. At fixed history the two Gaussian means are $a x_i\pm u_i$. Thus the integral is
$$
 \mathbb E_0\left[x_t^2\exp\left(-\frac{k^2}{2}\sum_{i<t}x_i^2\right)\right],
$$
where the subscript zero has dynamics $x_{i+1}=a x_i+w_{i+1}$. For $t\ge2$, integrate first over the last innovation. The factor $(1+a^2x_{t-1}^2)e^{-k^2x_{t-1}^2/2}$ is bounded. Each earlier fresh state has conditional expectation of $e^{-k^2x_i^2/2}$ at most $(1+k^2)^{-1/2}$. Thus the costs sum to a constant even for $a>1$.

**Several changes, $0<a<1$.** Set $H^2=C_a\log(eT/S)$ with a large constant. Choose an initial sign guess and use its stationary feedback while $|x_t|\le H$. Use zero command above $H$. Accumulate evidence for the opposite sign via
$$
 D\ \leftarrow\ \max\{0,D-2\widehat\sigma_t u_t(x_{t+1}-a x_t)\},
$$
starting at zero. When $D\ge H^2$, flip the guess and reset $D$ to zero. This is the usual cumulative sum test on the conditional log likelihoods.

The expected number of flips made from a correct guess is at most $S+T e^{-H^2}$. Indeed a crossing corresponds to some suffix of evidence since the previous reset with sum at least $H^2$. If the true sign changed within the evidence period since reset, charge one such change. The periods are disjoint. Otherwise the true sign equals the fixed guess throughout, and from each possible suffix start the exponential of the cumulative log ratio is a nonnegative mean-one martingale up to a change or a reset. Conditional on a correct guess at the start, the crossing probability is at most $e^{-H^2}$ by stopping at that threshold. Union counting over starts proves the bound. Changes just between two periods do not affect the latter argument.

The number of maximal intervals of incorrect guesses with both signs fixed is at most one plus a constant times $S$ and the number of flips from a correct guess. On incorrect slots the increment before reflection at zero has conditional mean $2u_t^2$. On any such interval the sum of raw increments is at most $H^2$ plus an overshoot at a possible final crossing. Reflection can only increase the sum, and the starting statistic is nonnegative. Since $|u_t|\le kH$, a crossing increment is at most $C H^2+C w_{t+1}^2\mathbf 1_{\{|w_{t+1}|>H\}}$. Summing first, then taking expectations with the predictable incorrect-slot indicator, gives
$$
 \mathbb E\sum_{t:\,\widehat\sigma_t\ne\sigma_t} u_t^2\le C S H^2 .
 \tag{20}
$$
Here and below, increasing the fixed constant in $H$ absorbs Gaussian tails even after multiplication by $T$.

It remains to pay for the above-threshold slots. Write $r_t=|x_t|$ and $V_t=r_t^2\mathbf 1_{\{r_t>H\}}$. Above the threshold the multiplier is $a<1$, and below it with a correct guess it is $\alpha<1$. For sufficiently small fixed $\epsilon>0$ and some $\rho<1$,
$$
 V_{t+1}\le \rho V_t+
 C u_t^2\mathbf 1_{\{\widehat\sigma_t\ne\sigma_t\}}+
 C w_{t+1}^2\mathbf 1_{\{|w_{t+1}|>\epsilon H\}} .
$$
For a wrong guess below the threshold and small noise, crossing requires $g r_t\ge(1-\epsilon)H$, so its cost is covered by $u_t^2=k^2 r_t^2$ times a constant. For large noise use the square inequality, retaining strict contraction above the threshold. This proves the display in all cases. Summing, using (20) and then (15), gives the first line of (3).

## 8. The critical controller

Suppose $a=1$. A run of wrong guesses now has multiplier $g=1+k>1$. Above a threshold the controller will separate two tasks. It will keep a bounded auxiliary state in the absence of disturbances and arrange that the difference from the actual state is a martingale with bounded moments per step. A small intended motion need not force an uninformative command.

Use $H^2=C_0(S+\log(eT))$ and $S\ge1$. This scale gives
$$
 H^2 S\asymp S^2+S\log(eT/S)
$$
because $\log S\le S$. Start with a positive guess. At a low slot $|x_t|<H$, use $u_t=-k\widehat\sigma_t x_t$ and retain the guess. When a slot begins with magnitude at least $H$, enter an active phase. Low slots are suspended until that phase ends. Test the threshold again after a phase, so several phases can follow each other.

### Implementing a virtual motion

At the start of a phase set $r=|x|$, $e=\operatorname{sign}(x)$ and $v=r$. Keep $r,e$ fixed. While $v>r/2$ use
$$
 s=(2r-v)/4,\qquad L=\max(s,L_*).
$$
The constant $L_*$ will be large. With probability $s/L$ draw $D=\operatorname{sign}(L+Z')$ for an independent standard normal $Z'$. Otherwise draw an independent fair sign $D$. Use fresh draws in each slot. Take the following action, measure the response and update:
$$
\begin{aligned}
 u_t&=-e\,\widehat\sigma_t L D,\\
 \zeta_t&=\operatorname{sign}(u_t(x_{t+1}-x_t)),\\
 v^+&=v-s\widehat\sigma_t\zeta_t,\qquad
 \widehat\sigma_{t+1}=\zeta_t .
\end{aligned}
 \tag{21}
$$
End the phase on reaching $v\le r/2$ or the end of the horizon. The variable $v$ stays below $2r$ and stays at least $r/8$ even on the last update. The slack $2r-v$ is multiplied by $5/4$ if the old guess matches the new report and by $3/4$ otherwise. At a completed phase the final $v$ is between $r/8$ and $r/2$.

Given the past before the fresh draws, $\mathbb E\zeta_t=\sigma_t(2\Phi(L)-1)$, where $\Phi$ is the standard normal cdf. This also holds conditional on $D$. Thus the actual mean motion in direction $e$ equals the mean virtual motion, since $L\mathbb E D=s(2\Phi(L)-1)$. Put
$$
 \Delta M_t=e(x_{t+1}-x_t)-(v^+-v)
$$
on active slots and zero elsewhere, and start $M$ at zero. Then $M$ is a martingale. Its increments have bounded conditional moments through order four, uniformly in $r,H,T$. For $s\le L_*$ the command is bounded. For $s>L_*$ the two controlled displacements agree unless $D=-1$ or $\zeta_t\ne\sigma_t$, with total probability at most $2\Phi(-s)$ and discrepancy at most $2s$. The additive innovation has bounded fourth moment. This proves the assertion without requiring independence of the displacement error and that innovation.

### Counting phases without assuming reliably observed switches

Let $A$ be the total number of active slots, $F$ the number of phases and $J$ the number of wrong reports $\zeta_t\ne\sigma_t$ on active slots. Let $N$ count runs of successive active phases, starting after a low slot. Write $Z=\sum_{i=1}^T w_i^2\mathbf 1_{\{|w_i|>\epsilon H\}}$, with $\epsilon$ a small constant satisfying $\alpha+\epsilon<1$. We have $\mathbb E Z^2\le C$ by a Gaussian tail bound and a sufficiently large $C_0$. We will use absolute constants in the counting bounds that are independent of $L_*,H$. We can require $H\ge L_*$ after choosing $L_*$.

On each phase the logarithm of the slack increases by at most $\log 2$ in total, including on a truncated phase. A mismatch between guess and report after the first slot of a phase requires a change of true sign or a wrong report at one of the two slots. Summing the logarithms gives
$$
 A\le C(F+S+J).
 \tag{22}
$$
A maximal interval of low slots with a wrong guess starts initially, after a change, or after an active slot with a wrong report, unless it starts after an active slot with a true change, already counted. A low slot with correct guess can start a run of activity only after noise of magnitude greater than $\epsilon H$. Thus
$$
 N\le 1+S+J+C Z/H^2.
$$
More explicitly, the first active slot after a wrong low interval is charged just once to that interval. Low slots keep the guess fixed.

For phase $j$ let $r_j$ be its initial magnitude and $m_j$ its total increment of $M$. The initial square of a run is at most $C H^2+C w_i^2\mathbf 1_{\{|w_i|>\epsilon H\}}$ from the preceding low slot. Inside a run, $r_{j+1}\le r_j/2+|m_j|$. Squaring and summing gives
$$
 H^2 F\le\sum_j r_j^2\le C(H^2N+Z+W),\qquad W=\sum_j m_j^2 .
 \tag{23}
$$

Here are the moment details used to close these estimates. With $M_*=\max_{t\le T}|M_t|$,
$$
 \mathbb E M_*^4+\mathbb E W^2\le C_{L_*}\mathbb E A^2 .
 \tag{24}
$$
For the first bound apply the $L^4$ martingale maximal inequality and expand the fourth power one step at a time. The linear increment has zero conditional mean. The remaining terms are bounded in expectation by $C_{L_*}\mathbb E[(1+M_*^2)A]$. Apply Cauchy–Schwarz and absorb, using $A\le A^2$. For the second, $W=M_T^2-2\sum_j M_{\mathrm{start}(j)}m_j$ by telescoping. The last sum is a martingale transform on individual slots with predictable multiplier equal to the value at the phase start. Its second moment is at most $C_{L_*}\mathbb E[M_*^2 A]$, which proves (24). All these quantities are integrable at every finite horizon by the increment bounds.

Write $J\le\Phi(-L_*)A+J'$ where $J'$ subtracts the conditional expectations from the mistake indicators. Its second moment is at most $\mathbb E A$. From (22) and (23),
$$
 A\le C\left(1+S+J+(Z+W)/H^2\right).
$$
First choose $L_*$ so the coefficient of $A$ from $J$ is at most $1/4$. Take $L^2$ norms, use (24) and then choose $C_0$ large enough to absorb the coefficient $C_{L_*}/H^2$ on $\|A\|_{L^2}$. The term $\sqrt{\mathbb E A}$ costs at most another quarter of this norm plus a constant. It follows that $\|A\|_{L^2}\le C S$.

### Paying for the motion

The largest $r_j$ is bounded by $C(H+\sqrt Z+M_*)$ by the within-run contraction and $|m_j|\le2M_*$. The same bound applies to the state magnitude on active slots by (21) and the martingale difference representation within a phase. It applies also to command magnitude. Thus the expected sum of $e_t^2$ on active slots is at most
$$
 C\mathbb E[A(H^2+Z+M_*^2)]\le C S(H^2+S)
$$
by (24). The $e$ in (21) is a direction, whereas $e_t$ is the tracking error of (15).

On low slots with wrong guess, the conditional expected increment of $x_t^2$ is $(g^2-1)x_t^2+1$. Sum over these slots using their predictable indicators. The telescoping increments over each such interval are bounded above by the square just after its final slot, at most $C H^2$ plus a large-noise charge as in (23). There are at most $1+S+J$ intervals, so their expected squared error is $O(SH^2)$. Correct low slots cost zero. This proves the critical upper bound. The controller only uses algebraic operations, comparisons and the indicated draws. It never evaluates $\Phi$.

## 9. An unstable mode pair

Assume $a>1$, $S\ge1$. Zero input gives an upper bound $C_a a^{2T}$ by summing the state variances. We construct a controller giving the other bound. Use
$$
 H^2=C_0[1+\log_+(T/B^2)],\qquad K=HB,\qquad B=b^S,\qquad b=2a-1 .
$$
Thus $T e^{-cH^2}\le C B^2$ for each of the finitely many positive constants $c$ below by taking $C_0$ large enough. The controller will allow small correct-sign states to follow the optimal law. At high states the closed-loop magnitude will nearly stand still on a correct prediction and grow by about $b$ on an incorrect one.

Write $r_t=|x_t|$. Low means $r_t<H$. Initially guess positive. At time $t\ge1$, if either $r_t$ or $r_{t-1}$ is high, set
$$
 \widehat\sigma_t=\operatorname{sign}\big(u_{t-1}(x_t-a x_{t-1})\big).
$$
Otherwise retain the guess. At zero take positive sign. Use $u_t=-k\widehat\sigma_t x_t$ at low slots. At high slots use
$$
\begin{aligned}
 u_t&=-\widehat\sigma_t\operatorname{sign}(x_t)\big((a-1)r_t+d(r_t)\big),\\
 d(r)&=H/4+\delta\,\frac{r^2 K}{(K+r)^2},\qquad
 0<\delta\le\min(1/4,(b-1)/4).
\end{aligned}
 \tag{25}
$$
Here $d(r)\le r/2$ for $r\ge H$. In either regime $c r_t\le |u_t|\le C r_t$ with $c>0$. An estimate from the previous response can differ from the previous sign only if $|w_t|\ge|u_{t-1}|$. In that event $r_t\le C_a|w_t|$ as well. This is why estimation errors at high states can be charged to large innovations.

### A coordinate for the two gains

Define
$$
 z=\psi(r)=r-\frac{r^2}{2(K+r)},\qquad
 h(z)=\frac{\delta}{8}\min(z^2/K,K).
$$
The derivative of $\psi$ lies between $1/2$ and one. On a correctly predicted high slot without the fresh noise the new radius is $r-d(r)$, and
$$
 \psi(r-d(r))\le z-H/8-h(z).
$$
Indeed $r^2K/(K+r)^2\ge\min(r^2/K,K)/4$. On the opposite sign the radius is $br+d(r)$. The identity
$$
 b\psi(r)-\psi(br)=\frac{b(b-1)K r^2}{2(K+br)(K+r)}
$$
gives $\psi(br+d(r))\le b z+H/4$. In the transformed coordinate the added damping therefore does not inflate the leading factor on a reversal.

Let $z_t=\psi(r_t)$ and $\nu_t=C_a |w_t|+|w_{t+1}|$, taking $w_0=0$. A flip slot is one with $t\ge1$ and $\sigma_t\ne\sigma_{t-1}$. We have the following pathwise bounds:
$$
\begin{aligned}
 z_{t+1}&\le z_t-H/8-h(z_t)+\nu_t
 &&\text{high, no flip},\\
 z_{t+1}&\le b z_t+H/4+\nu_t &&\text{high, flip},\\
 z_{t+1}&\le gH+\nu_t &&\text{low}.
\end{aligned}
 \tag{26}
$$
The first line includes a possible erroneous report of the previous sign. In that case $r_t\le C_a|w_t|$ pays for the difference between the two gains, by increasing the constant in $\nu_t$. We use the triangle inequality and the Lipschitz bound for $\psi$ throughout.

### Separating the effect of ordinary noise

Let $Q_0=0$ and
$$
 Q_{t+1}=(Q_t-H/16)_++\nu_t .
$$
For $H$ larger than a fixed constant the first three moments are uniformly bounded, and
$$
 \mathbb E Q_t^2\mathbf 1_{\{Q_t>H\}}\le C e^{-cH^2}.
 \tag{27}
$$
In this display the expectation applies to the product. To verify it, unroll the recursion. For each suffix of length $m\ge1$ its contribution is a sum of $m$ consecutive $\nu_i$ minus $(m-1)H/16$. The sum is at most $C$ times the sum of $m+1$ independent absolute standard normals, allowing a zero at the initial time. For $v\ge H$ the probability that this contribution exceeds $v$ is at most
$$
 2^{m+1}\exp\left(-c\frac{(v+(m-1)H/16)^2}{m+1}\right)
 \le C\exp(-c'v H-c' m H^2)
$$
by a union over signs and the normal tail, with smaller constants on the right. For $0\le v<H$ use the ordinary Gaussian tail for $m=1$ and sum $C e^{-c m H^2}$ for $m\ge2$. Integration proves the claims. In particular none requires independence between the transported state and the noise bound.

Take a fixed $D>g+1$ and put $Y_t=(z_t-DH-Q_t)_+$. It starts at zero. From (26), on every nonflip slot,
$$
 Y_{t+1}\le Y_t-h(Y_t).
 \tag{28}
$$
This follows from monotonicity of $h$, the $H/8$ drift paying for the $H/16$ decrement of $Q$, and $h(y)\le y$. A low slot gives zero directly. At a flip,
$$
 Y_{t+1}\le b Y_t+C(H+Q_t).
$$
If $i$ flips have occurred so far, iteration and the triangle inequality in $L^3$ give $\|Y_t\|_{L^3}\le C H b^i$. In this argument flip times are deterministic. The geometric series is summable after division by $b^i$. This step explains the oblivious-path convention.

Use the nonnegative function $V(y)=K y+y^3/K$ on $y\ge0$. Then
$$
 V(y)-V(y-h(y))\ge h(y)(K+y^2/K)\ge (\delta/8)y^2 .
$$
Telescope (28), charging an increase on a flip by the entire value just after it. Those values have expected sum at most
$$
 C\sum_{i=1}^S (K H b^i+H^3 b^{3i}/K)\le C K^2.
$$
The expected sum of $Y_t^2$ on the flip slots is itself at most $C K^2$ by the same moment bound. Thus
$$
 \mathbb E\sum_{t<T} Y_t^2\le C K^2 .
 \tag{29}
$$

### Counting visits just above the threshold

We include details to avoid charging a constant times $H^2$ at every ordinary slot. Call a noise large if $|w_i|>\epsilon H$ for a sufficiently small fixed $\epsilon>0$. The expected count of large noises is at most $C B^2$. A wrong low interval starts initially, at a flip, or just after a high slot with a mistaken report about that slot. In the last case the noise is large because the command there had size at least $cH$. Thus the expected number of maximal wrong low intervals is $O(1+S+B^2)$. As at the end of Section 8, telescoping the unstable low dynamics shows that their total expected squared error is bounded by
$$
 C H^2(1+S+B^2)+C T\mathbb E[w^2\mathbf 1_{\{|w|>\epsilon H\}}]\le C K^2
$$
for a standard normal $w$. A run of high slots begins after a wrong low interval or a correct low slot with large noise. Hence its expected number of starts is $O(B^2)$.

Call a slot exceptional if it is a flip or if either neighboring innovation in $\nu_t$ is large. There are $O(B^2)$ such slots in expectation. On each uninterrupted string of high nonexceptional slots $z_t$ decreases by at least $H/16$ per step by (26). The number of such strings is at most the number of high runs plus the exceptional count. Each string therefore has only $O_D(1)$ slots with $z_t\le (D+2)H$, and these cost $O(H^2)$ each. Include in this estimate also the exceptional high slots with that magnitude bound.

Finally on all slots with $z_t>(D+2)H$,
$$
 r_t^2\le C_D\left(Y_t^2+Q_t^2\mathbf 1_{\{Q_t>H\}}\right).
$$
Indeed if $Q_t\le H$ then $Y_t$ is at least $z_t/(D+2)$, and otherwise the two terms together cover $z_t$ up to constants. Use (27) and (29). High commands have magnitude at most $C r_t$, so (15) completes the upper bound. One can round $H$ upwards within a fixed factor and implement its logarithmic scale by comparisons with successive powers of two. The controller needs no estimate of the remaining number of changes.

## 10. Comparisons and limitations

[Kakade et al., Section 3 and Assumption 1](https://arxiv.org/pdf/2006.12466v1#page=6) explicitly flag the hardness of general optimistic planning and assume an oracle for that step. Their result is episodic and statistical, with policy class and moment hypotheses. A hardness result for an optimistic subroutine would still leave room for an algorithm that avoids it. Theorem 1 addresses the controller directly with a fixed quadratic stage cost, allowing arbitrary causal learning rules. Even its three-stage version has a known model. The hard part is choosing the mean of the **first** command before the independent Gaussian innovations that will be visible to the **second** decision.

[Minasyan, Gradu, Simchowitz and Hazan, Section 4](https://arxiv.org/pdf/2202.07890v1#page=14) already address computational hardness in online control. Their [Appendix F.4 reduction](https://arxiv.org/pdf/2202.07890v1#page=65) concerns optimization over state linear feedback for time-varying linear dynamics, with implications for proper convergent learners. [Choi et al., Section 2.3](https://arxiv.org/pdf/2510.16208v1#page=3) connect planning with binary quadratic optimization in a latent linear bandit problem with bilinear rewards. We rely on standard hardness of approximating maximum cut on graphs of bounded degree. See [Alimonti and Kann](https://www.cs.yale.edu/homes/aspnes/pinewiki/attachments/MarkovChains/alimanti-mis-cubic.pdf) and [Chuzhoy and Khanna, Theorem 5.1](https://www.cis.upenn.edu/~sanjeev/papers/journal_dir_multicut.pdf#page=24). The proposed reduction to Gaussian control uses smooth zero-coupling wells and an edge interaction after optimizing unrestricted noisy feedback.

[Sattar, Oymak and Ozay](https://arxiv.org/pdf/2208.13915v1#page=3) give a small-ball argument and finite-trajectory identification bounds. [Sattar et al.](https://arxiv.org/pdf/2609.22338v1#page=30) discuss bilinear synthesis including certificates of stability. Identification and finding a stabilizer do not suffice for the objective in (7). In (4) the learner can be given both at the outset.

The sign mechanism also has precedent. [Minasyan et al., Appendix F.3, Theorem F.3](https://arxiv.org/pdf/2202.07890v1#page=65) use an unpredictable scalar actuator, so the command cancels in conditional mean while a forewarned comparator can cancel an impulse. We credit that idea in Sections 5–6. The v1 statement prints a singleton sign set, but the argument uses a fair sign. The squared mean supplies a lower bound on the second moment. That example has one impulse, a state-only loss, a multiplier in $[0,1]$ and no change budget. The stopped tree in (16)–(17) instead tracks the weight left after a bounded number of reversals.

The fixed-sign decision in Section 7 is [Rantzer's rule, Theorem 2, equation (19)](https://proceedings.mlr.press/v144/rantzer21a/rantzer21a.pdf#page=6) specialized to scalar input coefficient one. In the Gaussian experiment the log likelihood ratio is twice the sum of the state residual times the command, with the same positive tie choice. Rantzer designs gains for a worst-case disturbance energy guarantee. Section 7 uses a stationary quadratic gain and bounds expected regret under Gaussian noise.

For switched linear models, [Zheng and Ye](https://arxiv.org/pdf/2407.02743v1#page=1) study identification with a constraint on times between switches. [Luo, Gupta and Kolar](https://arxiv.org/pdf/2111.03772v1#page=4) assume an available sequentially strongly stabilizing sequence. [Abbaszadeh Chekan and Langbort](https://arxiv.org/pdf/2207.10827v1#page=8) analyze a dwell-time condition. [Abbaszadeh Chekan, Etesami and Langbort](https://arxiv.org/pdf/2606.22223v1#page=1) analyze a model with revealed modes and a choice of dwell times. The paths in (2) can reverse repeatedly without warning, adjacent reversals are allowed and the true labels stay hidden. The stable controller uses a classical cumulative sum test. In all three regimes the square completion and the Gaussian change of measure are standard tools. The proposed results are the specific matching orders, including the critical controller and the interaction between late detection and subsequent amplification.

Theorems 1 and 2 disprove a universal guarantee under the stated benchmarks, the first conditional on a complexity assumption. They leave room for tractable structure in bilinear models, for weaker comparators and for positive guarantees on switching classes with extra information or a supplied stabilizer. A common stabilizer alone does not resolve general planning in the bilinear problem. The finite calculations check selected identities, optimizations and trajectories. The formal scope is listed separately. Human review is pending and priority has not been established.
