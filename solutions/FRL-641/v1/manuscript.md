# The cost of finding an actuator and the range of rates at a Fisher singularity

## 1. Two obstacles to a universal rate

A well-conditioned local experiment can still be **exponentially expensive to reach**. The controller may have to learn how to actuate a direction while the state grows in it. At the other extreme a single vanishing Fisher eigenvalue can conceal an entire range of rates, even when there is no stability problem.

I use expected regret
$$
 R_T(\pi,\theta)=\mathbb E_\theta^\pi\sum_{t=0}^{T-1}
 (\|y_t\|^2+\|u_t\|^2)-TJ^*_\theta,\qquad
 \mathcal R_T=\inf_\pi\sup_{\theta\in K}R_T(\pi,\theta).
$$
Here $K$ is a known family, $J^*$ is the optimal stationary average cost with the parameter known, and $u_t$ may use $y_{0:t}$ and independent randomization. The state is hidden. All examples have independent standard Gaussian process and measurement noises, identity cost matrices and known initial laws. Time zero is the first measured output. Write $\|\cdot\|$ for Euclidean or induced operator norm and $\|\cdot\|_F$ for Frobenius norm. Constants in $\lesssim$ and $\asymp$ are independent of horizon and, in the first theorem, dimension.

**Theorem 1.** Set $a=4$. For all sufficiently large $d$ and every $T\ge d$, the family
$$
 x_{t+1}=a x_t+B u_t+w_{t+1},\qquad y_t=x_t+v_t,\qquad B\in O(d)
 \tag{1}
$$
with the Gaussian initial law specified in Section 2 satisfies
$$
 \mathcal R_T\asymp a^{2d}+d^2\log(1+T/d).
 \tag{2}
$$
The lower bound holds for arbitrary causal rules. The upper bound uses polynomially many real arithmetic operations per round, with comparisons and square roots. The learner gets no stabilizer. The one-step input response reveals the parameter in the population, every actuator has singular values one, and the fixed optimal policy yields uniformly positive and bounded Fisher information per sample, even for local perturbations in all entries of $B$.

Thus a bound of the displayed form in the question, uniform in dimension and horizon with only polynomial dimension factors and logarithmic losses, fails. At $T=d$ even a constant-probability version fails. An additive system-dependent transient or a restriction to sufficiently large horizons can change that conclusion. The model has $C=I$ and **positive observation noise**. Knowledge of $A$ and $C$ only makes the lower bound stronger. Fisher information here always refers to the specified unknown coordinates.

**Theorem 2.** There are compact, open-loop identifiable families with three states, two noisy outputs, one input and a one-dimensional parameter for which a Fisher singularity gives each of the following behaviors.

* For every $1<p\le 2$ there is a family with a perturbation parameter $\lambda\ge 0$ known to the learner. Uniformly for small $\lambda$ and large $T$,
$$
 \mathcal R_T\asymp
 \sum_{n=1}^T\min\{n^{-1/p},1/(\lambda^2 n)\}.
 \tag{3}
$$
Use infinity in the second slot at zero. This gives every power in $(0,1/2]$ at singularity and a crossover to logarithmic growth off it.
* For every $s>0$ there is a singular family with rate $(\log T)^{1+2s}$ up to constants.
* For any $0\le l<h\le 1/2$ there is a single fixed singular family with lower and upper limits $l,h$ of $\log\mathcal R_T/\log T$. Even a limiting power need not exist.

More generally, for **every** convex response curve in (22) the same supremum in (28a) gives the upper and lower minimax orders. The upper procedure uses one exploratory action, then scalar monotone inversion and a data-dependent test. The oscillating examples are fixed before the horizon is chosen. Here a singular family means that the information under the respective optimal policies vanishes somewhere, and we keep open-loop identification in the same parameter coordinate there.

These are answers about uniform guarantees and the insufficiency of a singularity label. Theorems 1 and 2 do not give a computationally efficient classification algorithm for every fixed class. In particular the curved families in Theorem 2 go beyond [Liu's classification for a fixed affine model on a ball](https://arxiv.org/pdf/2611.01739v2#page=5). For positive output and control costs that result already caps the polynomial exponent at one half under its hypotheses. In Section 10 a third theorem gives an exponential growth law, including its first correction, for scalar input gains in $(0,1]$. All matrices are bounded there but the parameter range omits a nonstabilizable limit.

Sections 2–6 prove (2), Sections 7–9 give the singular examples, and Section 10 discusses families approaching the stability boundary.

## 2. The Gaussian experiment and a finite-horizon comparison

Let $p>0$ solve $p=1+a^2p/(1+p)$, put $b=p/(1+p)$, $k=ab$, $\alpha=a-k=a(1-b)<1$, and take $x_0\sim N(0,pI)$. In this section $b$ is a filter coefficient. Include all the learner's private coins in its information. For a fixed true $B$ the conditional state mean after observation satisfies
$$
 z_0=b y_0,\qquad z_t=b y_t+(1-b)(a z_{t-1}+B u_{t-1}).
$$
This follows by Gaussian conditioning, since posterior covariance $bI$ gives next prediction covariance $pI$. The posterior errors need not be independent across times. The innovations are independent with covariance $(1+p)I$, so
$$
 z_{t+1}=a z_t+B u_t+\eta_{t+1},\qquad
 \eta_{t+1}\sim N(0,\omega I),\qquad \omega=b^2(1+p).
$$
Here $\eta_{t+1}$ is independent of past outputs and actions. In expectation the stage cost is $\mathbb E(\|z_t\|^2+\|u_t\|^2)+d(1+b)$, by first separating $x_t$ from its fresh noise $v_t$ and then conditioning on the observation. In particular $J^*=d(1+b+p\omega)$, as also follows from the finite comparison below.

Define two discrepancies
$$
 m_0=b y_0,\qquad m_t=b y_t+(1-b)\alpha m_{t-1},\qquad
 D_t=B u_t+k z_t,\qquad E_t=B u_t+k m_t .
$$
The optimal stationary law is $u_t=-kB^\top m_t$. In general $z_t-m_t$ starts at zero and evolves either with multiplier $\alpha$ and forcing $(1-b)E_t$, or with multiplier $(1-b)\alpha$ and forcing $(1-b)D_t$ at the next step. Consequently on **every prefix** the sums of squared norms of $D$ and $E$ are within absolute factors, pathwise. Here and below the squared norm of a causal convolution with an absolutely summable scalar majorant is bounded in sum by the squared sum of the majorant times the input energy, by the triangle inequality in sequence space. Also $z_{t+1}=\alpha z_t+D_t+\eta_{t+1}$, whence, with $S_j=\sum_{t<j}\mathbb E\|D_t\|^2$,
$$
 \sum_{t<j}\mathbb E(\|x_t\|^2+\|u_t\|^2+\|z_t\|^2)\lesssim dj+S_j.
 \tag{4}
$$

For absolute constants $c,C>0$ and a fixed integer $h$,
$$
 c S_{(T-h)_+}-Cd\ \le\ R_T(\pi,B)\ \le\ (1+p)S_T+Cd.
 \tag{5}
$$
The upper bound follows by completing the square with potential $p\|z_t\|^2$, whose expected initial value is $pd\omega$. For the lower bound, set $p_0=0$, $p_{i+1}=1+a^2p_i/(1+p_i)$ and $k_i=ap_i/(1+p_i)$. The exact excess over the finite-horizon optimum is
$$
 U=\sum_{t<T}(1+p_i)\mathbb E\|B u_t+k_i z_t\|^2,\qquad i=T-1-t.
$$
Indeed the constant noise payments in the same completion are $d\omega p_i$ and the initial term is $p_T\mathbb E\|z_0\|^2$. The iterates enter $[9,p]$ at step two and contract there by at most $16/100$. Their summable errors put the finite optimum within $Cd$ of $TJ^*$, and the stationary law attains this average. To compare the discrepancies, let $j=(T-h)_+$. For $t<j$, the stable recursion for $z$ gives $\mathbb E\|z_t\|^2\lesssim d+S_j$ **at each time**. Therefore
$$
 S_j\le 2U+C(d+S_j)\sum_{i\ge h}(k_i-k)^2 .
$$
Choose $h$ to absorb the last coefficient. This avoids subtracting an uncontrolled terminal state. The bounds hold whenever the cost is finite, with infinite cost irrelevant to lower bounds.

### Local information

Perturb $B$ in direction $H$ while holding the optimal policy at its nominal rule. In the likelihood we hold the output history fixed. The derivative $F_t$ of the predicted output mean starts at zero and satisfies $F_{t+1}=\alpha F_t+H u_t$. The prediction covariances are parameter independent even for nonorthogonal perturbations, since inputs are known when predicting. Thus the Fisher quadratic form from $T$ outputs is $(1+p)^{-1}\sum_{t<T}\mathbb E\|F_t\|^2$. Under the nominal rule $z=m$ and the fresh innovation term in $F_{t+1}$ has covariance $k^2\omega HH^\top$. This gives the lower bound $c(T-1)\|H\|_F^2$. Stability of the scalar $z$ and $F$ recursions gives the matching upper bound, since $\mathbb E[u_tu_t^\top]\preceq CI$. These bounds persist on tangent directions and at stationarity.

No single proper finite-dimensional linear time-invariant controller stabilizes the full family internally. For a realization $u=Cr+Dy$, $r^+=Fr+Gy$, the characteristic determinant of the noiseless closed loop at the real point $a$ is
$$
 \det\begin{pmatrix}-BD&-BC\\-G&aI-F\end{pmatrix}.
$$
Changing the determinant sign of $B$ changes the sign of this determinant unless it is zero. A real Schur matrix has strictly positive characteristic determinant there. The obstruction already occurs across two possible orientations.

## 3. Two lower bounds with the same prior

Draw $B$ uniformly from the orthogonal group, independently of the initial state, noises and coins. Expectations in this section include that draw. Our use of a random unexplored subspace follows the rotational argument in [Chen and Hazan, Theorem 9](https://proceedings.mlr.press/v134/chen21c/chen21c.pdf). The uncertainty here is the input map.

### The first $d$ steps

Give an oracle the entire noise sequence, initial state and coins in advance and reveal $B u_t$ after each choice. Pad the history to one new orthonormal input direction per step, using the normalized component of the chosen input outside the directions so far, or an arbitrary measurable orthogonal completion if that component vanishes. Provide the images of the padded directions too. This simulates any original controller. Conditional on all the initial information, each new image is uniform on the unit sphere in the remaining output subspace. Indeed the remaining isometry is uniform by left and right invariance on the two complements. Conditioning on an adaptively chosen direction is legitimate since it is determined by the revealed history. Induction gives a uniform output frame conditional on the exogenous data.

Write $P_t$ for the projection off the first $t$ images. All terms due to earlier inputs disappear from
$$
 P_t x_t=P_t x_t^0,\qquad
 x_t^0=a^t x_0+\sum_{j=1}^t a^{t-j}w_j .
$$
At $t=d-1$ the squared norm on the right has distribution $(p a^{2t}+\sum_{j=1}^t a^{2(t-j)})\chi_1^2$. This gives an expected state cost of at least $c a^{2d}$. For $d\le T<d+h$, use $\mathbb E\|y_{d-1}\|^2\ge\mathbb E\|x_{d-1}\|^2$ and subtract $O(d^2)$. For larger horizons (4) forces $S_d\ge c a^{2d}-Cd^2$, and (5) applies. At $T=d$, even the projection of $y_{d-1}$ has the same law with one added to the variance. With absolute positive probability realized regret exceeds $c a^{2d}$ for large $d$. Averaging first over the orientation gives a fixed orientation with this failure probability for each algorithm.

### Two geometric statements behind the projection

The first statement is pathwise. Fix the exogenous data and a deterministic oracle rule. For every $t<d$, there exists a single orthogonal $B$ such that, with $s=x_t^0+v_t$ and $r=x_t-x_t^0$,
$$
 \|y_t\|^2=\|s\|^2+\|r\|^2.
$$
In fact we can keep every response before $t$ perpendicular to $s$. Start with any isometry. Given one whose responses before $j$ are perpendicular, choose a vector $v$ of the same length as $s$ perpendicular to all responses through $j$. Include each revealed padding image when padding is used. Their span has dimension at most $j+1<d$ since prior inputs and the new one lie in the span of the queried directions. Reflect the output space in the hyperplane perpendicular to $v-s$, using the identity for a zero difference. This sends $v$ to $s$ and fixes the previous responses. Composing the current isometry with the reflection leaves the history before $j$ unchanged. Thus the input at $j$ is unchanged, and its new image is perpendicular to $s$. Induct. The actuator in this argument may depend on the data, so this statement alone would not prove a randomized lower bound.

The second statement averages. For an orthonormal output frame and random vector $s$, suppose the expected squared coordinates of $s$ in that frame all agree. If the forced response $r$ has zero coordinates on a fixed subset of $d-t$ indices, Parseval gives
$$
 d\,\mathbb E\|s+r\|^2\ \ge\ (d-t)\mathbb E\|s\|^2.
$$
Indeed those coordinates contribute their original squares to the sum. In the padded Haar experiment, complete the frame after the first $t$ images using fresh uniform directions. Conditional on the exogenous data the frame has exchangeable columns, which verifies the moment premise even for the target $s$ including observation noise.

### The price of tracking the orientation

For the next argument return to the original observation experiment. Consider the richer data
$$
 \mathcal H_t=(\text{coins},x_{0:t},y_{0:t-1}).
$$
Integrate the rule at $t$ over fresh $v_t$, holding these data fixed. Define the matrix estimator
$$
 \widehat B_t^\top=-(kb)^{-1}\mathbb E[u_t v_t^\top\mid\mathcal H_t].
$$
This function of the data needs no parameter. The coefficient of $v_t$ in $m_t$ is $bI$. Projection onto the orthonormal scalar coordinates of $v_t$ in conditional mean square gives
$$
 \mathbb E\|E_t\|^2\ge (kb)^2\mathbb E\|\widehat B_t-B\|_F^2 .
 \tag{6}
$$
For any estimator $\widehat B$ on those data, we claim
$$
 \mathbb E\|\widehat B-B\|_F^2\ge
 \frac{d^2(d-1)^2}
 {2(d-1)\sum_{r<t}\mathbb E\|u_r\|^2+d(d-1)^2}.
 \tag{7}
$$
To see this, differentiate the likelihood along $B\exp(sH)$ for $H=e_i e_j^\top-e_j e_i^\top$, $i<j$. Each score is $L_H=\sum_{r<t} w_{r+1}^\top BH u_r$. At fixed data the actions are fixed, even for a discontinuous policy. Right invariance makes the integral of the derivative of the density times the test function (differentiating their product) zero. Take the test function $\langle\widehat B-B,BH\rangle_F$. Its derivative is $-2+\langle\widehat B-B,BH^2\rangle_F$. Since $\sum_H H^2=-(d-1)I$, summing yields
$$
 d(d-1)=\mathbb E\left\langle\widehat B-B,\ \sum_H BH L_H-(d-1)B\right\rangle_F .
$$
These integrations can be performed over the compact group at fixed data first. Integrating over data is justified by the second moments of the estimator and scores, using Cauchy–Schwarz. Infinite risks need no inequality, and an infinite average stage cost already proves the regret lower bound. The matrices $BH$ are mutually orthogonal of squared norm two and orthogonal to $B$. Martingale orthogonality gives $\sum_H\mathbb E L_H^2=(d-1)\sum_{r<t}\mathbb E\|u_r\|^2$. This proves (7). For related integration over the orthogonal group see [Wahl](https://arxiv.org/abs/2107.08723).

For $N=(T-h)_+$ put $X=S_N/d^2$. Apply (4) to each prefix and sum (6)–(7), using the energy equivalence of $D,E$ and $d\ge2$. We obtain
$$
 X\ \gtrsim\ \sum_{t<N}\frac{1}{d(1+X)+t}
 \ \ge\ \log\!\left(1+\frac{N/d}{1+X}\right).
$$
Because $\log(1+X)\le X$, this implies $X\gtrsim\log(1+N/d)$. Now (5) and the first lower bound give the lower side of (2).

## 4. Learning the columns before the state escapes

We use epochs of lengths $L_0,L_1,\ldots$ with $L_0=d^2$, $L_{j+1}=2L_j$, extending the rule past $T$ for analysis. Partial last epochs are allowed. All constants below can be fixed in the stated order for sufficiently large $d$. The controller uses the following convention for any complete pilot. After the final probing input, read the next output to finish the estimates, take action zero at this readout step and begin feedback at the following step. This keeps the first fresh observation separate. Epochs use disjoint observations.

### A fixed estimate

Write $M$ for an estimate of $B$. Accept a square matrix only if its singular values lie in $[1/2,2]$, otherwise return $I$. For failed inversions also return $I$. These tests can be made by positive semidefinite tests on the Gram matrix, using elimination with diagonal pivoting and checking zero rows. Call an estimate good if $\|M-B\|\le\epsilon$ for a small absolute $\epsilon\in(0,1/100)$. Such an estimate is accepted.

Starting from state $x$, reset the memory to zero and use $u_t=-k M^\top m_t$ with the recursion in Section 2. Put $g=(1-b)\alpha$. The deterministic matrix on $(x_t,m_{t-1})$ is
$$
 \begin{pmatrix}aI-kb BM^\top&-kg BM^\top\\ bI&gI\end{pmatrix}.
$$
At $M=B$ this is a repeated scalar block with characteristic polynomial $(z-\alpha)^2$. Some fixed power has norm below $1/4$, uniformly in $d$. By telescoping that power, the norm is at most $1/2$ for all good matrices if $\epsilon$ is sufficiently small. Thus the transition powers are bounded by $C r^t$ for an absolute $r<1$. In particular the norm of the trajectory at time $t$, including current actions and outputs, is bounded by $C r^t\|x\|$ plus the convolution of a geometric sequence with the norms of the noises up to then.

For a good estimate held for $N$ steps with fresh noises, the expected cost satisfies
$$
 \mathbb E\sum_{t<N}c_t\le NJ^*+
 C\big(\|x\|^2+d+N\|M-B\|_F^2\big),\qquad
 \mathbb E\|x_N\|^2\le Cd+C r^{2N}\|x\|^2.
 \tag{8}
$$
For the first inequality start instead at an independent $N(0,pI)$ state. The covariance of $m_t$ is bounded in operator norm by the geometric series for the linear response to independent noises. Since $E_t=k(I-BM^\top)m_t$, (5) and the energy equivalence give the desired error term. Replacing the initial state by zero can only decrease this expected quadratic cost. Adding back the deterministic response from $x$ costs at most $C\|x\|^2$, with zero expected cross term. This argument also works conditionally when $M,x$ are fixed before the first fresh measurement noise.

### The initial pilot

A pulse of size $P$ on column $i$ at time $t$ gives the estimate $(y_{t+1}-a y_t)/P$ of that column. Its noise numerator is
$$
 \zeta_t=w_{t+1}+v_{t+1}-a v_t,
 \tag{9}
$$
independent of the size of the state, though correlated with the current measurement. Large pulses on all columns without cancellation could multiply the startup cost by a dimension factor. The following schedule avoids that loss.

Put $m=\lfloor d/2\rfloor$, $K=d-m$, $P=d^3 3^K$. Use $u_t=P e_{t+1}$ for $0\le t<m$, then
$$
 u_m=-P\sum_{t=0}^{m-1}a^{m-t} e_{t+1}.
$$
At time $m+1$ all pulse contributions have canceled, exactly, for every $B$. The expected cost so far is $O((P^2+d)a^{2m})=O(a^{2d})$, since $9<16$. Keep the $m$ column estimates from (9).

For $m\le j<d$ at time $t=j+1$, let $U$ be the first $j$ true columns and $M_j$ their estimates. Replace $M_j$ by the zero rectangular matrix if its norm exceeds two. Form
$$
 v=-a M_j^\top y_t,\qquad q=\max(P,\|v\|/2),\qquad
 u_t=(v,q,0,\ldots,0).
$$
Here $v$ without a subscript denotes an input vector. Append the column $(y_{t+1}-a y_t-M_j v)/q$ to $M_j$. After the readout apply the square-matrix acceptance test and hold this estimate for the rest of the epoch. Save it for the next epoch.

Let $Z$ be the maximum norm of the fresh Gaussian noises of this epoch (including $w_{L_0}$). On $Z\le D\sqrt{L_0}$, for any fixed large $D$, the operator errors $e_j$ satisfy
$$
 e_m\le C\sqrt d\,Z/P,\qquad
 e_{j+1}\le\sqrt5\, e_j+C Z/P.
 \tag{10}
$$
Indeed before noise the new error column is $(U-M_j)v/q$, so appending it increases the old operator norm by a factor at most $\sqrt5$. These bounds imply $e_j\le C_D\sqrt{dL_0}(\sqrt5)^K/P$, exponentially small in $d$. Induction thus also justifies that no clipping occurs.

For the state during these last $K$ steps let $\Pi=I-UU^\top$. Its component $\Pi x_t$ equals $\Pi x_t^0$ exactly, with the notation in Section 3. Before adding $w_{t+1}$, the component on the known span has norm at most $a\epsilon\|x_t\|+2a\|v_t\|$. Outside the span, the new pulse adds along a single fresh column. For some fixed $r_0<1$ on the event of (10),
$$
 \|x_{t+1}\|^2\le r_0 a^2\|x_t\|^2+
 C\big(a^2\|\Pi x_t^0\|^2+P^2+\|v_t\|^2+\|w_{t+1}\|^2\big).
 \tag{11}
$$
For explicit slack, the new pulse satisfies $q^2\le P^2+(1+\epsilon)^2a^2\|x_t+v_t\|^2/4$. Bound the squared norm of a sum by $5/4$ times its main squared norm plus five times the remainder squared norm, first for $x_t+v_t$, then for the new pulse plus $a\Pi x_t^0$, then to add $w_{t+1}$. Include the squared known component by orthogonality before the last step. This gives $r_0=3/4$.

Multiply (11) by the good noise indicator, take expectations and divide by $a^{2(t+1)}$. The projected uncontrolled contribution is at most $C(d-j)$ by isotropy, with no conditioning needed. The initial normalized energy at $m+1$ is $O(d)$. Since $P^2/a^{2(m+1)}$ stays bounded, convolution with $r_0^i$ bounds the normalized energy at each $t=j+1$ by $C(d-j+1)$, including $j=d$. For example $d r_0^{j-m}\le C(d-j+1)$ and $\sum_{i\ge0}(d-j+1+i)r_0^i\le C(d-j+1)$. Summing back in original units gives $O(a^{2d})$ through the readout and the following state. The input bound $\|u_t\|^2\le C(\|y_t\|^2+P^2)$ in this phase gives the same cost order.

For use in (8), take the good noise event only through the pilot, with the same threshold. It determines a good estimate before feedback. The expected total cost of any prefix of this first epoch is $O(a^{2d})$, including the polynomial term $L_0 J^*$. The exceptional event is handled as follows. With clipping, gross costs plus terminal squared norm are at most $\exp(C L_0)(1+\|x_0\|^2+Z^2)$ pathwise, by a fixed one-step norm bound with additive pulse terms of size at most $\exp(Cd)$. For a standard $d$-dimensional normal $G$, $\mathbb E e^{\|G\|^2/4}=2^{d/2}$. A union bound and Cauchy–Schwarz therefore make the exceptional contribution at most $e^{-c L_0}$ by choosing $D$ large, then taking $d$ sufficiently large. This also shows
$$
 \mathbb E\|M-B\|_F^2\le C d^2/L_0,\qquad
 \Pr(\|M-B\|>\epsilon)\le e^{-cL_0}.
 \tag{12}
$$

## 5. Estimation from closed-loop data

In an ordinary epoch of length $L$, hold the accepted matrix $M$ from the preceding epoch and reset the memory at the start. Use the feedback of Section 4 until an observation has norm exceeding $D_1\sqrt L$ for a fixed constant $D_1$ chosen below. Call this an alarm. The response to an alarm is specified in Section 6. On a path without alarm, form the next estimate using $n=L-1$ pairs in this epoch, numbered from zero. Let
$$
 G=\sum_{t<n} u_tu_t^\top,\qquad Y_t=y_{t+1}-a y_t,\qquad
 M'=\left(\sum_{t<n}Y_t u_t^\top-a k b n M\right)G^{-1}.
 \tag{13}
$$
Apply the acceptance convention to $M'$. Write $A_0$ for no alarm. Conditional on the past and on the initial state $x$ before the fresh measurements, the two estimates we need are
$$
 \Pr(A_0,\ \|M'-B\|>\epsilon)\le e^{-cL},
 \tag{14}
$$
valid even for a bad $M$, and for good $M$,
$$
 \mathbb E[{\bf1}_{A_0}\|M'-B\|_F^2]\le
 C\big(d^2/L+d\|x\|^2/L^2\big).
 \tag{15}
$$
All probabilities in this section can be taken on the experiment in which feedback continues without the guard. The actual rule and this continuation agree until the first alarm.

### Why the correction is needed

Before drawing $v_t$, condition on the state and everything earlier. Then $u_t=\mu_t-kb M^\top v_t$ with $\mu_t$ measurable then. Thus $\mathbb E[v_tu_t^\top\mid\text{past},x_t]=-kb M$, and (9) gives the following noise matrix in the numerator after subtracting $BG$:
$$
 N=\sum_{t<n}(w_{t+1}+v_{t+1})u_t^\top
 -a\sum_{t<n}v_t\mu_t^\top
 +akb\sum_{t<n}(v_tv_t^\top-I)M.
 \tag{16}
$$
In particular, using ordinary uncorrected least squares would leave a term proportional to the epoch length.

### High-probability control without an assumption on the starting estimate

We detail the estimates because merely having a finite second moment of the estimation error could be inadequate for the next, longer epoch.

On $A_0$, $\operatorname{tr}G\le CL^2$ by the memory recursion. For each unit input vector $s$, $s^\top u_t$ conditionally has Gaussian variance at least $(kb/2)^2$, since $M$ was accepted. At each trial the conditional probability of absolute value exceeding $kb/4$ is at least a fixed $p_0>0$, uniformly over the shift. The probability of fewer than $np_0/2$ such trials is at most $e^{-c n}$, by multiplying the conditional bounds $1-p_0(1-e^{-\gamma})$ for the negative exponential of each indicator with small fixed $\gamma>0$. A Euclidean net of mesh $c_1/L$ on the unit sphere has at most $(1+2L/c_1)^d$ members by disjoint balls. On $A_0$ changing a unit vector by that mesh changes its Gram quadratic form by at most $2Cc_1L$. Choose $c_1$ small. As $L\ge d^2$ and $d$ is sufficiently large, this gives $G\succeq c_2 LI$ on $A_0$ except on probability $e^{-cL}$.

Here is the Gaussian mixture estimate used twice below. For predictable vectors $s_t$, a fixed unit vector $v$, and centered independent-of-the-past Gaussian innovations $\xi_t$ with covariance $\sigma^2 I$, write
$$
 H=\sum s_ts_t^\top,\qquad r_v=\sum s_t(v^\top\xi_t)/\sigma .
$$
The exponential of $h^\top r_v-h^\top Hh/2$ has expectation one for each fixed $h$ by conditioning. Average with $h\sim N(0,I/L)$ and complete the square to obtain
$$
 \mathbb E\frac{\exp(r_v^\top(H+LI)^{-1}r_v/2)}
 {\det(I+H/L)^{1/2}}=1.
$$
Thus on $\operatorname{tr}H\le C L^2$, outside a set of probability $e^{-c_\delta L}$,
$$
 \left\|\left(\sum\xi_t s_t^\top\right)(H+LI)^{-1/2}\right\|\le \delta\sqrt L
 \tag{17}
$$
for any fixed $\delta>0$ and fixed $\sigma$. Indeed apply Markov's inequality, $\det(I+H/L)\le(1+CL)^d$, and a half-net of at most $5^d$ output directions, losing a factor two. The dimension cost is absorbed since $d\log(1+CL)=o(L)$ uniformly as $d$ grows. This is the self-normalized mixture argument of [Abbasi-Yadkori, Pál and Szepesvári](https://arxiv.org/abs/1102.2670).

For the first sum in (16), use $s_t=u_t$ and the joint next innovation $w_{t+1}+v_{t+1}$. For the second use $s_t=\mu_t$ and the fresh observation noise. They use different filtrations and need no independence from each other. Except on probability $e^{-c_\delta L}$,
$$
 \Big\|\sum_{t<n}(v_tv_t^\top-I)\Big\|\le\delta L.
$$
For each direction this is the centered chi-square tail from $(1-2z)^{-n/2}$, using a quarter-net of size $9^d$ for the quadratic form. On this event $\sum\mu_t\mu_t^\top\preceq 2G+CLI$ by $\mu_t=u_t+kbM^\top v_t$. Hence on $A_0$ the trace tests for (17) hold, and either resulting $H+LI$ is bounded by $C G$ under the lower Gram bound. It follows that $\|NG^{-1}\|\le C\delta$ there, using $\|(H+LI)^{1/2}G^{-1}\|^2\le C/(c_2 L)$. Choose $\delta$ small compared with $\epsilon$. This proves (14), since an estimate that close will be accepted.

For (15), on the good event of the preceding calculation the squared error is at most $C\|N\|_F^2/L^2$. Each of the first two sums in (16) separately has orthogonal increments in mean square. The last sum has second moment in squared Frobenius norm at most $Cnd^2$ since $\mathbb E\|v_tv_t^\top-I\|_F^2=d^2+d$. On the unrestricted good-controller continuation the geometric bound gives $\sum\mathbb E(\|u_t\|^2+\|\mu_t\|^2)\le C(dL+\|x\|^2)$. Thus $\mathbb E\|N\|_F^2\le C d(dL+\|x\|^2)$. After acceptance any remaining exceptional path costs at most $9d$ in squared estimation error. This proves (15).

## 6. Recovery, boundary moments and the upper bound

At the last step $t$ of any epoch of length $L$ put a mark on that epoch if
$$
 a\|y_t\|+\|u_t\|>\sqrt L
 \tag{18}
$$
or if it had an alarm. Marking is decided **before** the next output. The initial epoch in Section 4 uses just (18). Thereafter:

* After a mark, run a special epoch. Use $d$ pure consecutive column pulses of size $P_L=D_2\sqrt{dL}$, one readout step, then hold the accepted pilot estimate for the rest of the epoch. There is no alarm in a special epoch. Save the pilot estimate.
* Otherwise run the ordinary epoch in Section 5. At the first alarm, starting at that very step, replace the remainder with the same special procedure truncated to the time left. There is no need to pass an estimate after an alarm. Without alarm save (13).

This rule is causal. In particular the alarm is tested before applying a potentially dangerous feedback input. We prove the following estimates for the end state $x^+$ (the state just before the next epoch), mark event $F$, and saved estimate $M^+$ on unmarked epochs:
$$
\begin{aligned}
 \mathbb E\|x^+\|^2&\le C d,&
 \mathbb E[{\bf1}_{F}(L+\|x^+\|^2)]&\le e^{-c_1 L},\\
 \Pr(F^c,\ \|M^+-B\|>\epsilon)&\le e^{-c_2 L},&
 \mathbb E[{\bf1}_{F^c}\|M^+-B\|_F^2]&\le Cd^2/L .
\end{aligned}
 \tag{19}
$$
Constants $c_1,c_2$ need not agree. Below $Z$ denotes the maximum of the norms of the epoch's $v_t,w_{t+1}$. For fixed $s>0$, $Z>s\sqrt L$ has probability at most $e^{-c_s L}$ by the normal bound in Section 4. The exponent can be made arbitrarily large by increasing $s$. The same holds with any fixed polynomial moment of $L+Z$ inserted.

### Special and initial epochs

Take a sufficiently large fixed $D$ and then $D_2$ large compared with $D/\epsilon$. On $Z\le D\sqrt L$ every complete special pilot, even one started at an alarm, gives operator error at most $\epsilon$ by summing the squared errors of the columns in (9). For a special epoch starting at $x$, the squared norms up through the first feedback state sum to at most
$$
 C a^{2d}(\|x\|^2+P_L^2+Z^2).
$$
This follows by summing geometric growth of the homogeneous dynamics and of inputs bounded by $P_L$ over at most $d+1$ steps. Stable continuation on the same event gives a bound $C a^{2d}(\|x\|^2+P_L^2+L Z^2)$ for the entire gross cost and terminal squared norm. On the complementary event a crude recursion using the acceptance bound gives $\exp(C_0 L)(1+P_L^2+\|x\|^2+Z^2)$. The exponent $C_0$ is independent of the pulse scale. Choose $D$ large enough that this last event contributes at most $e^{-cL}(1+\|x\|^2)$ in conditional expectation. For an epoch that starts special after a previous mark, its noises are fresh conditional on the incoming history and state. Its full or partial conditional expected gross cost is at most
$$
 C a^{2d}(\|x\|^2+L^2).
 \tag{20}
$$

We use (20) only for such starts. When an alarm begins a pilot within an ordinary epoch the triggering noise is selected, so we use the pathwise bounds below.

At the terminal step on the first event, the homogeneous response from the pilot has decayed for $L-d-O(1)$ steps. Consequently the sum of the left side of (18) and $\|x^+\|$ is at most $e^{-cL}\|x\|+C Z+e^{-cL}$ by geometric decay, absorbing the fixed polynomial and $a^d$ factors. Its second moment is $O(d)+e^{-cL}\|x\|^2$ up to absolute constants, since $\mathbb E Z^2\lesssim d+\log L$ and for the terminal noise contribution one can use the sharper geometric convolution bound
$$
 \mathbb E\left(\sum_{i\ge0}r^i N_i\right)^2\le
 \left(\sum_{i\ge0}r^i\right)\sum_{i\ge0}r^i\mathbb E N_i^2\le C d,
$$
where $N_i$ are the norms of the noises, in reverse order, zero outside the epoch. This does not condition the noises on pilot success. The pilot noise term multiplied by $a^d$ has the extra geometric decay. For the marked moment, if the terminal bound exceeds $\sqrt L$, either $Z>c'\sqrt L$ or $e^{-cL}\|x\|>c'\sqrt L$. In the second case even $L$ is paid for by $C e^{-2cL}\|x\|^2$. Combining with the exceptional event proves the first row of (19) conditionally with right sides $Cd+e^{-cL}\|x\|^2$ and $e^{-cL}(1+\|x\|^2)$, adjusting exponents. The pilot's expected squared Frobenius error before acceptance is at most $C d^2/P_L^2$, by (9). The large-noise exception covers rejection, giving the second row independently of $x$.

The initial epoch has the same terminal estimates. Its pilot length differs by one, and the initial homogeneous response is bounded by $\exp(Cd)(1+\|x_0\|+Z)$ through the readout, using the input clipping and cancellation schedule. The full feedback phase gives the required decay. Equations (10) and (12) give the estimate row. Integrating over $x_0$ starts the induction.

### Ordinary epochs

Use (19) from the preceding epoch of length $L/2$. Let $J$ denote an ordinary start and $x$ the incoming state. Pathwise on $J$,
$$
 \|x\|\le \sqrt{L/2}+U,\qquad U=\|w_{\rm prev}\|+a\|v_{\rm prev}\|,
 \tag{21}
$$
where the noises are those of the preceding last transition and measurement. This follows from (18). We use unconditional Gaussian tails of $U$, since the mark and the saved estimate may depend on the preceding measurement.

On $J$ with a good incoming estimate, $U\le s\sqrt L$ and $Z\le s\sqrt L$, the stable bound in Section 4 precludes an alarm for sufficiently large $D_1$ and precludes (18) for sufficiently small fixed $s>0$. Indeed the initial contribution at the terminal step is exponentially small. Thus the unconditional probability of an ordinary epoch with an alarm, with a mark or with a bad incoming estimate is at most $e^{-c_3 L}$. This uses only the preceding **estimate** exponent $c_2$, which is fixed by (12), (14) and the special pilot. It never requires propagating a mark exponent unchanged through successive doublings.

For clarity we bound the costs on these rare paths. Before the alarm the controlled outputs and actions are bounded by $C\sqrt L$. At the alarm the state norm is at most $C(\sqrt L+U+Z)$ by (21) or the last guarded step. If there is no alarm the same bound holds at the end. Even when fewer than $d+1$ steps are left, on $Z\le D\sqrt L$ the pilot and stability bounds give the pathwise gross cost plus terminal squared norm on $J$ at most
$$
 C a^{2d}(L^2+U^2+L Z^2).
$$
For $Z>D\sqrt L$ use the crude $\exp(C_0 L)$ estimate as before with (21), increasing $D$ once to accommodate all crude bounds. Hence the rare paths just identified contribute at most $e^{-c_4 L}$ by Cauchy–Schwarz, as $d\le\sqrt L$ and $U$ has polynomial moments. This argument needs no fresh-noise assumption at the alarm time.

The remaining ordinary paths can be bounded by extending the good incoming controller without the guard. Its expected terminal second moment, including the start indicator, is at most $Cd+C r^{2L}\mathbb E\|x\|^2$ by (8). For the new estimate row use (14) on every ordinary start and (15) on good starts. Bound the bad-start contribution to mean square by $9d$ times its probability. Together with the special calculation, the recurrence for the terminal second moment is at most $C d+C e^{-c L}\mathbb E\|x\|^2$, giving a uniform $C'd$ by induction. The marked moment then has the stated exponential bound. These estimates prove (19) with uniform constants.

### Summing the costs

The contribution of a special start to any prefix's expected gross cost is exponentially small by (20) and the preceding marked moment. On the ordinary starts with a good estimate compare the pre-alarm cost with the entire unguarded cost through the requested prefix, using nonnegativity. The post-alarm costs and bad starts have already been bounded. The event of an ordinary good start is determined before the fresh noises, so (8) gives, for any $N\le L$, expected cost at most
$$
 N J^*+C\left(d+\mathbb E\|x\|^2+
 L\mathbb E[{\bf1}_J\|M-B\|_F^2]\right)+C
 \le N J^*+C'd^2 .
$$
There are at most $C\log(1+T/d)$ epochs for $T\ge d$. Section 4 pays for the first one and this last inequality pays for all subsequent epochs. This proves (2). Storage for the feedback, pilot and running sums is $O(d^2)$ real numbers apart from counters. No operator on a space of candidate policies has to be optimized. The pulse sizes can be exponential, and the complexity assertion is for real arithmetic, without a claim on finite-precision implementation.

## 7. A singular experiment with full open-loop identification

We change models. A simple way to get informative or uninformative feedback is to arrange that the uncontrolled response and the input response change in opposite directions under the current controller. The two-state example in [Liu, Section 7.2](https://arxiv.org/pdf/2611.01739v2#page=11) uses a related mechanism. Here an additional latent coordinate keeps the conditional variance constant. This lets us prescribe the mean separation directly.

Fix $r_0=1/16$ and let the unknown scalar be $\theta\in[0,r_0]$. Let $f$ be known, convex, continuously differentiable with $f(0)=0$ and $0\le f'\le 1/16$. Put
$$
 b=1+\theta,\qquad \alpha=1+\theta/2-f(\theta),\qquad
 \gamma=\sqrt{4-2\alpha^2}.
$$
Use independent standard Gaussian coordinates throughout. The hidden state $(z_t,s_t,r_t)$ has independent standard initial coordinates, and
$$
 z_{t+1}=w_{1,t+1},\quad s_{t+1}=w_{2,t+1},\quad
 r_{t+1}=2\alpha z_t+\gamma s_t+b u_t+w_{3,t+1},\qquad
 (Z_t,Y_t)=(z_t+v_{1,t},r_t+v_{2,t}).
 \tag{22}
$$
The open-loop state matrix squares to zero. These plants are stabilizable and detectable, and the one-step input response $(0,b)^\top$ identifies $\theta$ with derivative of norm one. This stable subclass addresses the singular-rate question. It is separate from the startup obstruction in (1).

Conditional on $Z_t$, $z_t$ has mean $Z_t/2$ and variance $1/2$. Consequently the exact observation problem is
$$
 Y_{t+1}=\alpha Z_t+b u_t+\xi_{t+1},\quad
 Z_t\sim N(0,2),\quad \xi_{t+1}\sim N(0,6),
 \tag{23}
$$
with independent fresh variables and independent parameter-free $Y_0$. In particular $\xi_{t+1}$ is independent of the history through $u_t$. The variance is $2\alpha^2+\gamma^2+2$. The optimal stationary gain and cost are
$$
 k(\theta)=\frac{\alpha b}{1+b^2},\qquad
 u_t^*=-k(\theta)Z_t,\qquad J^*=8+\frac{2\alpha^2}{1+b^2}.
$$
Write $k_0=k(0)=1/2$. Direct differentiation gives $1/8\le k'(\theta)\le 1$ on the interval. Indeed $\alpha'\ge7/16$, $b/(1+b^2)\ge 0.49$, and $\alpha(b^2-1)/(1+b^2)^2<1/16$. With the true optimal law frozen, the derivative of the conditional mean is $-(f'(\theta)+k(\theta)-k_0)Z_t$. The per-observation Fisher information is
$$
 \tfrac13\big(f'(\theta)+k(\theta)-k_0\big)^2 .
 \tag{24}
$$
In particular $f'(0)=0$ gives singularity at a point where the gain has nonzero derivative.

Let $n=T-1$ and write
$$
 D_n(\pi,\theta)=\sum_{t<n}\mathbb E_\theta(u_t+k(\theta)Z_t)^2,\qquad
 V_n=\inf_\pi\sup_\theta D_n(\pi,\theta).
$$
Completing the square in $u_t^2+Y_{t+1}^2$ in conditional expectation and summing gives
$$
 R_T(\pi,\theta)=(1+b^2)D_n(\pi,\theta)+\mathbb E_\theta u_n^2+4-J^* .
 \tag{25}
$$
The terminal action can be zero. Thus $V_n-C\le\mathcal R_T\le C V_n+C$.

### A common estimator and a rate bound

Put $F(x)=f(x)+x^2$. Define $h_n$ by $F(h_n)=\min(n^{-1/2},F(r_0))$ for $n\ge1$. We show, uniformly in these functions for sufficiently large $n$,
$$
 c n h_n^2\le V_n\le C\left(1+\sum_{j=1}^n h_j^2\right).
 \tag{26}
$$
At time $t$ take
$$
 u_t=-K_t Z_t,\qquad K_t=k(\widehat\theta_t)+h_{t+1}.
$$
Start with estimate zero. After $j$ samples set $G_j=\sum_{t<j}Z_t^2$ and
$$
 A_j=G_j^{-1}\sum_{t<j}(K_t-k_0)Z_t^2,\qquad
 B_j=G_j^{-1}\sum_{t<j}Z_t((1-K_t)Z_t-Y_{t+1}).
$$
Use zero if $G_j=0$. Otherwise invert $x\mapsto f(x)+A_j x$ at $B_j$ after clipping the latter into the image of $[0,r_0]$. This function is increasing since $A_j\ge h_j$. The actual equation is
$$
 B_j=f(\theta)+A_j\theta-G_j^{-1}\sum_{t<j}Z_t\xi_{t+1}.
$$
The last term $N_j$ has second moment $6\mathbb E[1/G_j]=3/(j-2)$ for $j>2$, conditioning on the independent context sequence. In particular this step does not condition on the fitted gains. Convexity implies $|f(y)-f(x)|\ge f(|y-x|)$. For $e=|\widehat\theta_j-\theta|\ge h_j$ clipping therefore gives
$$
 |N_j|\ge f(e)+h_j e\ge (e/h_j)F(h_j).
$$
When $h_j=r_0$ the error bound is automatic. Otherwise $\mathbb E e^2\le C h_j^2$ for $j\ge3$. The gain is chosen before the fresh context, so its squared error costs at most $C h_j^2$ in expectation at step $j$. The first few terms are bounded. This proves the upper estimate. Bisection within $h_j$ for the projected inverse preserves the order. One may also use dyadic upper brackets within a factor two for each $h_j$ in the rule, since the lower bound on $A_j$ still holds.

For the converse compare $0$ with $x=c_0 h_n$ for a small constant $c_0>0$. The Gaussian chain rule applied to all $n$ pairs, including coins, gives
$$
 {\rm KL}(P_0,P_x)=\frac1{12}\sum_{t<n}
 \mathbb E_0\big(x(u_t+k_0 Z_t)-f(x)Z_t\big)^2
 \le C\big(x^2D_n(\pi,0)+n f(x)^2\big).
 \tag{27}
$$
If $D_n(\pi,0)\ge c_1 n x^2$ we are done. Otherwise this divergence can be made below $1/8$, using $f(x)\le c_0 f(h_n)$ and $n F(h_n)^2\le1$. Yet if both risks are below $c_1 n x^2$, the test choosing the gain closer to the action vector in squared residual $\sum(u_t+k Z_t)^2$ errs with probability at most $1/8$ under each model for small enough $c_1$ and large $n$. Indeed $\sum Z_t^2\ge n$ except with exponentially small probability, the two fitted vectors are separated by at least $x\sqrt n/8$ there, and Markov's inequality controls the true residual. This contradicts Pinsker's inequality. It proves (26).

## 8. Accumulating local estimation loss

A two-law bound alone can miss a logarithm. For any $0<r\le r_0$, set $A=f'(r)+r$. Then
$$
 V_n\gtrsim A^{-2}\log(1+n A^2 r^2).
 \tag{28}
$$
Use a prior with density $(2/r)\sin^2(\pi x/r)$ on $[0,r]$. Its Fisher information is $4\pi^2/r^2$. Let $D$ be the prior mean of $D_n(\pi,\theta)$. At step $t$ the history includes $Y_t$ and excludes $Z_t$, an independent fresh variable. Project $u_t$ on $Z_t$ as in (6). The estimator $\widehat k_t=-\mathbb E[Z_t u_t\mid\text{history and coins}]/2$ uses only those data, with the expectation taken over the fresh context. This gives
$$
 \mathbb E (u_t+k(\theta) Z_t)^2\ge 2\mathbb E(\widehat k_t-k(\theta))^2.
$$
In the likelihood at fixed data the mean derivative in (23) is
$$
 u_i+(k_0-f'(\theta))Z_i
 =u_i+k(\theta)Z_i-(k(\theta)-k_0+f'(\theta))Z_i .
$$
The prior-averaged data information through $Y_t$ is thus at most $C(D+t A^2)$ by orthogonality of the scores from the Gaussian regressions. The prior score is orthogonal in expectation to the data score. Integration by parts in $\theta$ of the joint density times $\widehat k_t-k(\theta)$ gives correlation of this error with the joint score equal to $\mathbb E k'(\theta)\ge1/8$. The endpoints vanish. The finite-risk case justifies integration by Cauchy–Schwarz as in (7). This is the scalar van Trees inequality.

Sum the resulting bounds and compare the sum to an integral:
$$
 D\gtrsim\sum_{t<n}\frac1{r^{-2}+D+t A^2}
 \ge A^{-2}\log\!\left(1+\frac{n A^2 r^2}{1+D r^2}\right).
$$
Since $A\ge r$, $\log(1+D r^2)\le D A^2$. This gives (28) for every policy. Keeping $D$ inside this calculation accounts for information acquired through costly actions.

### An exact rate for every curve in (22)

In fact one can replace the sandwich (26) by a single expression. For $0<x\le r_0$ put
$$
 H(x)=x+f(x)/x,\qquad
 M_n=\max\left\{1,\ \sup_{0<x\le r_0}
 \frac{\log(1+n x^2 H(x)^2)}{H(x)^2}\right\}.
 \tag{28a}
$$
Uniformly over the specified convex functions, for sufficiently large $n$,
$$
 V_n\asymp M_n .
 \tag{28b}
$$
The extra logarithm inside the supremum measures the length of time for which errors at a given scale accumulate. In particular one need not sum the largest error over different parameters separately at every time.

For the lower bound use (28) with $r=x/2$. Convexity gives $f'(x/2)\le2 f(x)/x$ and hence $A\le2H(x)$. The function $u\mapsto\log(1+cu)/u$ decreases for $c>0$ by concavity of the logarithm. Thus (28) supplies at least a constant times the expression inside the supremum. At $x=r_0$ that expression is at least $c\log(en)$ for large $n$ since $r_0\le H(r_0)\le 1/8$. This also handles the constant in (25).

For computation we may take any $M$ between $M_n$ and $4M_n$. One such choice is four times the maximum of one and the values at $r_0, r_0/2, r_0/4,\ldots$ down to and including the first point at most $1/\sqrt n$. Indeed below that cutoff the expression is at most one. For each larger $x$ take a grid point $g\in[x/2,x]$. Put $P(x,h)=\log(1+nx^2 h^2)/h^2$. Then
$$
 P(g,H(g))\ge P(g,H(x))\ge(g/x)^2 P(x,H(x))\ge P(x,H(x))/4.
$$
The first step uses monotonicity of $f(x)/x$ and decrease of $P$ in its second argument. The second uses concavity of the logarithm with that argument fixed.

**A thresholded controller.** Take the single exploratory action $u_0=Q=C_0\sqrt M$. Then $Y_1-Q=Q\theta+\eta$ with $\eta=\alpha Z_0+\xi_1$ centered normal of variance at most nine. It is independent of subsequent contexts and regression noises. The contribution of this action to $D_n$ is $O(M)$. At $i=1,\ldots,n-1$ use prior pairs $1\le t<i$ to form
$$
 G_i=\sum_{1\le t<i} Z_t^2,\qquad
 A_i=\frac{\sum_{1\le t<i}(K_t-k_0)Z_t^2}{G_i},\qquad
 S_i(x)=Qx+\sqrt{G_i}(f(x)+A_i x).
$$
Use zero for a term with a zero denominator. The available statistic
$$
 R_i=Y_1-Q+\frac{\sum_{1\le t<i}Z_t((1-K_t)Z_t-Y_{t+1})}{\sqrt{G_i}}
     =S_i(\theta)+N_i
$$
has $N_i=\eta-\sum_{1\le t<i} Z_t\xi_{t+1}/\sqrt{G_i}$. Given the contexts from time one on, $N_i$ is centered normal of variance at most fifteen. This assertion concerns the **difference** after cancellation. The gains and the signal $S_i$ can depend on the same noises.

Invert $S_i$ after clipping $R_i$ to its range on $[0,r_0]$. Let $y_i$ be this root or a lower approximation within $\Delta=\sqrt{M/n}$ by bisection. The rule is
$$
 \widehat\theta_i=
 \begin{cases}
 y_i,& R_i\ge D\sqrt{\log(e+n y_i^2/M)},\\
 0,&\text{otherwise},
 \end{cases}
 \qquad K_i=k(\widehat\theta_i),\quad u_i=-K_i Z_i.
 \tag{28c}
$$
The threshold constant $D$ is sufficiently large and then $C_0$ is sufficiently large. In particular $A_i\ge0$, and the quantity used for $K_i$ is available before $Z_i$. The sum of squared estimation errors in expectation controls the remaining risk up to a constant, since $k$ is Lipschitz and $\mathbb E Z_i^2=2$.

**False positives.** If $\widehat\theta_i>2\theta$, then $R_i\ge S_i(y_i)$ even in the upper clipping case. Because $S_i$ is convex and vanishes at zero, $S_i(\theta)\le S_i(y_i)/2$. Thus $N_i\ge R_i/2$. In particular, for every $u>0$,
$$
 \Pr(\widehat\theta_i>2\theta,\ \widehat\theta_i^2>u)
 \le (e+nu/M)^{-4}
$$
for $D$ large by the Gaussian tail. Integration in $u$ gives a contribution at most $CM/n$ per step to mean square. On the rest of the sample space the squared error is at most $\theta^2$. This proves the rate if $z=n\theta^2/M$ is bounded, including $\theta=0$.

**Detection.** Now take $z$ larger than a sufficiently large absolute constant. Write $H=H(\theta)$ and $W=M H^2$. From (28a),
$$
 W\ge \log(1+zW),\qquad W\ge\log z .
$$
Indeed $W\in(0,1]$ is impossible by concavity and $\log(1+z)>1$. Put $i_0=\lceil C_1 M/\theta^2\rceil$ for a sufficiently large absolute $C_1$. For $i\ge i_0$ except on probability $O(z^{-4})$, $G_i\ge i/2$ by the chi-square tail, since $M\gtrsim\log(en)$ and $z\le n$. On this event
$$
 S_i(\theta)\ge Q\theta+\sqrt{i/2}\,f(\theta)
 \ge \min(C_0,\sqrt{C_1/2})\sqrt{W}.
$$
Take these constants large relative to $D$. Except on additional probability $O(z^{-4})$ the noise satisfies $|N_i|\le S_i(\theta)/4$, using the deterministic lower bound just obtained. No independence between the random signal and noise is needed. Convexity and monotonicity now put the exact clipped root in $[3\theta/4,5\theta/4]$, since the signal at a fraction of $\theta$ is at most that fraction of $S_i(\theta)$ and the reverse holds for larger arguments. Thus $y_i\ge\theta/2$ using $\Delta=\theta/\sqrt z$, and $R_i$ exceeds the threshold at $y_i\le 5\theta/4$. We conclude
$$
 \Pr(\widehat\theta_i<\theta/2)\le C z^{-4},\qquad i\ge i_0 .
$$

**Continued estimation.** For $i\ge 4i_0$, except on probability $O(z^{-4})$, we have $A_i\ge c\theta$ and $G_i\ge i/2$. To check this, the last half of the prior contexts has squared energy at least $i/4$ and the entire history at most $4i$, up to exponentially small probabilities. The expected energy of indices in that half with $\widehat\theta_t<\theta/2$ is at most $C i z^{-4}$ by independence from $Z_t$. By Markov's inequality it exceeds $i/8$ with probability at most $C' z^{-4}$. Every other index has $K_t-k_0\ge\theta/16$.

For any $x\in[0,r_0]$, convexity gives $|f(x)-f(\theta)|\ge |x-\theta| f(\theta)/\theta$. On the successful detection and energy events, projection onto the signal interval therefore gives
$$
 |\widehat\theta_i-\theta|\le \Delta+\frac{|N_i|}{c\sqrt i\, H}.
$$
Integrate using the unconditional second moment of $N_i$, and on exceptional events use the false-positive estimate and the remaining $\theta^2$ bound. Up to $4i_0$ the total is at most $C(M+i_0\theta^2)=O(M)$. For later steps the total is at most
$$
 C\left(M+n\theta^2 z^{-4}+H^{-2}\log(e+z)\right)=O(M).
$$
Here $\log z\le M H^2$. If there are no later steps the first estimate suffices. This proves (28b) with one large action, then scalar inversions to accuracy $\Delta$, requiring $O(\log(en))$ evaluations per round given evaluation access to $f$.

### A uniform crossover

Take any fixed $q>1$, set $p=\min(q,2)$ and $f(x)=\lambda x+c_q x^q$ with $c_q=1/(32q)$ and $0\le\lambda\le1/32$. Then $F(x)\asymp\lambda x+x^p$ on the interval, with constants allowed to depend on $q$. Thus
$$
 h_n^2\asymp\min\{n^{-1/p},1/(\lambda^2 n)\}.
$$
The finitely many indices affected by the cap are included by adjusting constants. This proves the upper bound in (3). For $\lambda=0$, (26) gives the matching power. For $\lambda>0$ let $n_*=\lambda^{-2p/(p-1)}$. Up to $n_*$ the sum has order $n^{1-1/p}$ and (26) suffices. Beyond $n_*$ it has order $\lambda^{-2}(1+\log(n/n_*))$. Apply (28) with $r=\lambda^{1/(p-1)}\le r_0$, so $A\asymp\lambda$. This proves the second regime, including the transition. The additive constants in (25) can be absorbed uniformly for large $T$, since even the smallest sum over the stated $\lambda$ diverges. For $q=2$ one can also take $f(x)=0$ at singularity and obtain the square-root rate by (26). At the other extreme, $q$ arbitrarily close to one gives arbitrarily small positive powers.

### A logarithmic continuum

For any fixed $s>0$, take $f(x)=c_s x(\log(e/x))^{-s}$ for $x>0$ with continuous extension at zero. The derivative is $c_s(L^{-s}+sL^{-s-1})$ where $L=\log(e/x)$, increasing from zero as $x$ increases. Choose $c_s>0$ small enough for Section 7. At large $n$ one has $h_n\asymp n^{-1/2}(\log n)^s$, by substitution in $F$ and convexity. The upper bound in (26) is $O((\log n)^{1+2s})$. Take $r=n^{-1/4}$ in (28), for which $A\asymp(\log n)^{-s}$ and $\log(1+n A^2 r^2)\asymp\log n$. The orders match. Each example has singular information in (24) and nonzero open-loop derivative at the singular point.

## 9. One fixed class with no limiting exponent

Write $p_-=l/(1-l)$ and $p_+=h/(1-h)$, so $0\le p_-<p_+\le1$. Define $A(0)=0$ and make $A$ continuous and piecewise linear on $[0,\infty)$ with alternate slopes $p_-,p_+$ on successive intervals with endpoints
$$
 0,\ 2,\ 2^2,\ 2^4,\ 2^8,\ 2^{16},\ldots .
$$
The ratio of consecutive endpoints tends to infinity. Set
$$
 f(x)=\frac1{32}\int_0^x\exp\{-A(\log(r_0/u))\}\,du .
$$
Since $A$ increases to infinity in the weakly monotone sense, this defines a convex $C^1$ function with $f'(0)=0$. For $x=r_0 e^{-z}$,
$$
 \tfrac12 x f'(x)\le f(x)\le x f'(x),\qquad
 F(x)\asymp x\exp(-A(z)).
 \tag{29}
$$
In fact the slope bound one gives $f'(u)\ge (u/x)f'(x)$ for $u\le x$ and $A(z)\le z$, which absorbs the $x^2$ term.

For all large $n$, $n h_n^2$ is nondecreasing, as $F(x)/x$ is nondecreasing. Thus (26) places $V_n$ between $c n h_n^2$ and $C n h_n^2\log(en)$. At $x=h_n=r_0 e^{-z}$ equation (29) gives
$$
 \log n=2(z+A(z))+O(1),\qquad
 \log(n h_n^2)=2A(z)+O(1).
$$
Because $p_-\le A(z)/z\le p_+$, these relations confine the limiting exponents to $[l,h]$. At successive large endpoints $z$ of the prescribed intervals, $A(z)/z$ tends alternately to the two slopes. Rounding $F(r_0 e^{-z})^{-2}$ up to an integer changes $\log h_n$ by $o(1)$, since $F(cx)\ge cF(x)$ for $c\ge1$ within the domain. Both limits occur. The risk diverges by (29) and $A(z)\to\infty$, so (25) transfers the log exponents to the regret.

Formula (28b) supplies a matching order for any of these curves. If $l>0$, even the simpler endpoint formula $n h_n^2$ suffices. For $0<u\le x$ the lower bound on the slope of $A$ gives $f'(u)\le (u/x)^{p_-}f'(x)$. By scaling the integral the same yields $F(u)\le (u/x)^{1+p_-}F(x)$ since $p_-\le1$. For $j\le n$ with both inverses uncapped, use this with $u=h_n$ and $x=h_j$, obtaining $h_j^2\le(n/j)^{1/(1+p_-)}h_n^2$. Summation gives $V_n\asymp n h_n^2$. Thus even a pointwise matching rate can have distinct logarithmic slopes in the limit. This completes Theorem 2.

## 10. Approaching an uncontrollable unstable plant

The constants behind a class-dependent analysis matter even in dimension one. We give a more precise negative result for the literal class without uniform stabilizability. Logarithms in this section are natural.

**Theorem 3.** Fix $a=4$, and use (1) in dimension one with the orthogonality condition replaced by an unknown scalar gain $\beta\in(0,1]$. Keep the same initial law and costs. Then
$$
 \log \mathcal R_T=
 2T\log a-\frac{(\log T)^2}{2\log a}
 +O\big(\log T\log\log T\big).
 \tag{30}
$$
This is one fixed, bounded, **noncompact** family. Every member is controllable and observable, with open-loop input derivative one. At the missing endpoint the unstable mode cannot be controlled. The comparator is the steady-state average in the question. Replacing it by a finite-horizon optimum would change the accounting substantially.

Let $b,p,\omega$ denote the filter constants in Section 2. As the input is known when predicting, the filter keeps the same error variance. The control Riccati root $P_\beta$ satisfies $P_\beta=1+a^2P_\beta/(1+\beta^2 P_\beta)$. Hence
$$
 J^*_\beta=1+b+\omega P_\beta,\qquad
 c/\beta^2\le J^*_\beta\le C/\beta^2 .
 \tag{31}
$$
Indeed $\beta^2P_\beta$ is the positive root of $X^2-(a^2-1+\beta^2)X-\beta^2=0$. The optimal law uses gain $a\beta P_\beta/(1+\beta^2 P_\beta)$ on the posterior and stabilizes the mean. The same completing-square argument as in Section 2 gives the displayed average, or one can iterate the increasing scalar Riccati map from zero to its unique positive fixed point and take the Cesàro mean. The fixed optimal rule gives positive local information for each $\beta>0$ by the predictor derivative argument there, since the fresh innovation enters the action with nonzero coefficient.

### Lower bound from a sequence of scales

Write $L=\log T$, take $T$ large, and set
$$
 m=\left\lceil\frac{L/2+2\log L}{\log a}\right\rceil,\qquad
 G=\sqrt T\,L^4,\qquad \beta_j=a^{m+1-T}G^{m-j},\quad 0\le j\le m .
$$
All these gains lie in $(0,1]$. Suppose a policy has regret at most $\beta_0^{-2}$ on every one of them. By (31) its expected gross cost under $\beta_j$ is at most $CT/\beta_j^2$. Thus
$$
 \Pr_{\beta_j}(|u_j|>H_j)\le C/L^2,\qquad
 H_j=\sqrt T\, L/\beta_j.
$$

Use the fictitious plant with zero gain just to compare histories. Under it, with probability $1-o(1)$, $|u_j|\le H_j$ holds for all $j<m$. To prove this, let $E_j$ denote the first violation at $j$. For comparing with $\beta_j$ through $y_j$, modify the rule so that on its first violation before $j$ the actual current and later inputs are zero. Record the violation before overriding the command. Until a violation all histories are unchanged, so the probability of $E_j$ is unchanged under either plant. On the modified complete history including states and coins the divergence from zero gain to $\beta_j$ is at most
$$
 \frac{\beta_j^2}{2}\sum_{i<j} H_i^2\le C T L^2/G^2=C/L^6
$$
by the Gaussian chain rule. The observation kernels agree conditional on the states. By Pinsker and the bound under $\beta_j$, the zero-gain probability of $E_j$ is at most $C/L^2+C/L^3$. Sum over $O(L)$ times. The same stopped comparison through $y_m$ transfers the no-violation event to $\beta_m$ with loss $O(L^{-3})$.

In $y_{T-1}/a^{T-1}$ the contribution of the first $m$ controls on that event has absolute value at most $C\beta_m H_{m-1}\le C/L^3$. The later controls contribute at most $C\beta_m a^{-m}(\sum_{i=m}^{T-2}u_i^2)^{1/2}$ by Cauchy–Schwarz. Under $\beta_m$ its mean square is at most $C T a^{-2m}=o(1)$ by the assumed gross cost. But the normalized uncontrolled output is centered normal with variance at least $p$. Even without any independence from the controls, the terminal measurement then has expected square at least $c a^{2(T-1)}$. This contradicts $C T/\beta_m^2=C T a^{2(T-1-m)}$. Consequently $\mathcal R_T\ge\beta_0^{-2}$, which has logarithm equal to the right side of (30) within the displayed error.

### Upper bound by escalating pulses

For the upper bound change the scales to
$$
 m=\left\lfloor\frac{L/2-4\log L}{\log a}\right\rfloor,\qquad
 G=\sqrt T/L^4,\qquad P_j=a^T G^{j-m},\quad 0\le j\le m .
$$
Write $P=P_0$, $n=\lceil 4L^2\rceil$ and $D=C_* L$ with a sufficiently large fixed $C_*$. Use large enough $T$ so $G>2a$, $m+2<n<T$. Clip all inputs in absolute value at $T a^T$. The rule uses $T$.

1. Apply the positive pulses $P_j$ in order. Just after pulse $j$ read $d_j=y_{j+1}-a y_j$. Stop at the first $d_j\ge D$ or at $j=m$. In either case apply
$$
 u_{j+1}=-\sum_{i=0}^j a^{j+1-i}P_i .
$$
This is bounded by $2aP_j$ and cancels the pulse response exactly at $j+2$.
2. If detection occurred, use $\widehat\beta=d_j/P_j$ and $u_i=-a y_i/\widehat\beta$ from $i=j+2$ through $n-1$, subject to clipping. With no detection use zero. From $n$ onward always use zero.

Let $Z$ be the largest absolute value of $x_0$, the process noises and the observation noises through the horizon. Choose a fixed small $\eta>0$ such that $(a+2)\eta\le1/(100a)$. Consider the event
$$
 Z\le\eta\max(D,\beta P).
 \tag{32}
$$
On this event each $d_j$ differs from $\beta P_j$ by at most $(a+2)Z$. If $\beta P\ge 2D$ there is detection at zero. In every detection case the relative error is small enough that $|a(1-\beta/\widehat\beta)|\le 1/2$, since the reading is at least $D$ and for $\beta P\ge 2D$ its error is at most $\beta P/(100a)$. For $j>0$ at detection, $\beta P_j\le 2GD$ by the preceding failed test. With no detection $\beta a^T\le 2D$.

The probing and cancellation cost is at most $C(P_j^2+a^{2j} Z^2)$, since $G>2a$ bounds the forced state at each step by a constant times the most recent pulse, and the uncontrolled state by $Ca^t Z$. With detection the state on entering feedback has norm at most $C a^j Z$. Without clipping the stable recursion bounds $|x_i|$ for $j+2\le i\le n$ by
$$
 C(2^{-(i-j-2)}a^j+1) Z.
$$
There is in fact no clipping on (32). When $\beta P\ge 2D$ the commands are bounded by $C Z/\beta\le C P$. Otherwise $Z\le 2\eta D$ and detection implies $\beta\ge D/(2a^T)$, so the commands are at most $C a^m a^T<Ta^T$ for large $T$. The bounds therefore follow by induction. The feedback cost through $n-1$ is at most $C(a^{2m}+n)Z^2/\beta^2$ and $|x_n|\le C Z$. After time $n$ the cost is bounded by $C a^{2(T-n)}Z^2$.

When $\beta P\ge 2D$, integrate these bounds using $\mathbb E Z^2\le C L$ and $\beta^{-2}\le P^2/(4D^2)$. The term $C(a^{2m}+n)L/\beta^2$ is $o(T)/\beta^2$, and $a^{2(T-n)}L\lesssim P^2$. For the other detections, $P_j^2\le C P^2+C G^2D^2/\beta^2$ and $Z^2\lesssim D^2$ on (32). Here $G^2D^2+(a^{2m}+n)D^2=o(T)$. With no detection the entire cost is bounded by $C a^{2T}(1+Z^2)\le C D^2(1+D^2)/\beta^2=o(T)/\beta^2$. Thus the good-event contribution to expected gross cost is at most
$$
 C P^2+o(T)/\beta^2 ,
 \tag{33}
$$
uniformly in $\beta$.

For the complement use only clipping. Propagating inputs and noises gives gross cost at most $C a^{2T}(Z^2+T^3+T^2\beta^2 a^{2T})$. By a union bound for the scalar normal tails, the expected contribution is at most
$$
 C a^{2T} T^4\big(1+(\beta P)^2G^{2m}\big)
 \exp\{-c\eta^2(D^2+(\beta P)^2)\}.
$$
Since $\log G^{2m}=O(L^2)$, a fixed sufficiently large $C_*$ makes this at most $P^2=a^{2T}G^{-2m}$. By (31), subtracting $T J^*_\beta$ absorbs the second term of (33). We obtain $\mathcal R_T\lesssim P^2$. Expanding $2m\log G$ proves (30).

The same log asymptotic is possible in the presence of a Fisher singularity. Take the independent direct sum with any family (22) at $f'(0)=0$, parameters varying independently. The sum cost and the separate upper policies give the upper bound. For the lower bound fix the second parameter and simulate that component internally with extra random coins for any coupled rule. Its own regret is bounded below by a constant negative amount by (25), also with the other system providing independent randomness conditional on its fixed parameter. The first component still faces the lower bound. Both parameters are identified by the open-loop input responses.

## 11. Prior results and limits

The original [Lale et al. conclusion](https://arxiv.org/pdf/2002.00082v1#page=12) motivates interactive exploration. Their [Assumption 2.1](https://arxiv.org/pdf/2002.00082v1#page=4) imposes open-loop stability. Extending that paper's two-thirds rate to all stabilizable and detectable plants would need a separate argument. [Ziemann and Sandberg](https://arxiv.org/pdf/2201.01680v1#page=18) ask how regret should depend on system properties. Their local information lower bounds motivate the distinction between informative feedback and the cost of reaching it. For the distinction between controller and parameter identification in shrinking neighborhoods of structured LQR, see also [Liu](https://arxiv.org/abs/2609.37063).

Exponential startup and the rotational argument have precedent. [Chen and Hazan, p. 11](https://proceedings.mlr.press/v134/chen21c/chen21c.pdf#page=11) give a noiseless lower bound with a random state matrix and identity actuator. [Tsiamis et al.](https://proceedings.mlr.press/v178/tsiamis22a.html) analyze exponential dimension dependence associated with underactuation. [Jedra and Proutiere](https://arxiv.org/abs/2109.14429) give expected-regret guarantees of order $d^2\log T$ up to logarithmic factors in the equal-dimensional case with an unknown input matrix under nondegeneracy in the fully observed setting, with a stabilizer supplied to the learner. [Wahl](https://arxiv.org/abs/2107.08723) studies van Trees inequalities on the orthogonal group. Section 3 uses the invariant measure directly with adaptive, potentially asymmetric controls. The proposed result in (2) is the joint startup and long-run law in a fully actuated, partially observed family, including the exponential base without a polynomial factor on that term.

For fixed structured LQG, [Liu, v1, Theorems 1 and 2](https://arxiv.org/pdf/2611.01739v1#page=5) and [Corollary 5](https://arxiv.org/pdf/2611.01739v1#page=6) already classify expected minimax growth for the stated affine families on compact balls. See [v2, Theorems 1 and 2](https://arxiv.org/pdf/2611.01739v2#page=5) and [Corollary 4](https://arxiv.org/pdf/2611.01739v2#page=6) for the output-cost bound. The finite-horizon optimum used there differs from the steady-state total by a bounded term under that paper's hypotheses. The output-cost result excludes linear growth and allows rational polynomial exponents up to one half, including [a cube-root example](https://arxiv.org/pdf/2611.01739v1#page=14). The paper also gives a terminating algebraic procedure for state cost under additional input conditions and uses [pulse selection and monitored restarts](https://arxiv.org/pdf/2611.01739v2#page=8). We use those general ideas in Sections 4–6. We make no polynomial-time assertion about that general procedure.

Here $O(d)$ in (1) is the orthogonal group, the structural dependence in (22) is allowed to be nonaffine, and the endpoint in Section 10 is excluded from its family. These changes are essential to the comparisons. In particular (30) concerns worst-case expected quadratic regret over a vanishing actuator range. [Liu's work on an unknown input gain](https://arxiv.org/abs/2610.26665) studies adaptive stabilization and almost-sure asymptotics in a different scalar experiment.

The proposed results leave open efficient matching guarantees for much broader **fixed** well-conditioned families with an allowed system-dependent transient. The finite calculations are checks of specific identities and policies. Formal coverage is listed separately. Priority is unestablished and human review is pending.
