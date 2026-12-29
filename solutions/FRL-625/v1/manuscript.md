# The price of a large control input

## 1. The growth of a cost changes the answer

An unknown linear plant can be probed with a large input. If disturbances have bounded size, a single such input can be very informative. The cost of the experiment depends on what “Lipschitz” means far outside the range of the comparison controllers.

The distinction matters for FRL-625. [Simchowitz, Singh and Hazan, Assumption 3](https://arxiv.org/pdf/2001.09254v1#page=6) allow the Lipschitz constant on a ball of radius $R$ to grow as $LR$, so their condition includes quadratic growth. A globally Lipschitz cost has one constant on the entire space. We address both readings and give a quantitative interpolation. We use their full cost feedback, their bounded oblivious disturbances and a quantitative stability class for the comparator. At the end we explain why mere stability without uniform bounds leads to another answer.

### Proposed theorem

Let $T\ge2$ be an integer and $1\le p\le2$. Assume convex costs with Lipschitz constant at most $L R^{p-1}$ on each Euclidean ball of radius $R\ge1$ in the joint output and input space. We can subtract the constant $c_t(0,0)$ in the analysis. Allow a peak constraint $\|u_t\|\le U$, where $U$ may be infinite. The quantitative size and decay bounds are in §2. When there is a cap, require it to meet or exceed a fixed threshold sufficient for bounded control in that class. Put
$$
 r=\min\{U,T^{1/(p+1)}\},\qquad
 V_p(T,U)=T^{2/3} r^{-(2-p)/3},\qquad
 d=1+\lfloor\log_2 T\rfloor .
$$
With $U=\infty$ the first minimum uses its finite argument. For the minimax expected policy regret $\mathcal R_p(T,U)$, we propose
$$
 c\min\{V_p(T,U),T^{2/3}/d\}-1
 \ \le\ \mathcal R_p(T,U)\ \le\ C V_p(T,U).                            \tag{1}
$$
The upper constant depends polynomially on dimensions and quantitative bounds. The lower bound already holds for the family in §6 with fixed dimensions and uniform bounds, choosing the unknown entry's magnitude for each horizon, so the two inequalities apply together to any bounded class of the stated type containing that family. This is a worst-case result over plants, disturbances and costs. The upper bound holds against every member of the specified comparison class, so comparison with the infimum of costs in this class is allowed. The lower rate also holds with probability at least $2/5$ on some fixed instance for each learner. The uncapped upper bound holds pathwise. No random component in the disturbances is assumed for the upper bound.

* For globally Lipschitz costs and no input cap the rate is exactly of order $\sqrt T$. More generally for every fixed $p<2$ the uncapped rate is $\Theta(T^{p/(p+1)})$ as $T$ grows.
* Under the paper's Assumption 3 the worst-case exponent is $2/3$. The lower bound is $\Omega(T^{2/3}/\log(2T))$, enough to rule out even a polylogarithmic multiple of $\sqrt T$. We leave a logarithmic gap at this endpoint.
* With a constant actuator limit even globally Lipschitz costs have exponent $2/3$. For $p=1$, any policy guaranteeing $\widetilde O(\sqrt T)$ uniformly must permit inputs of size at least $\sqrt T$ up to logarithms. For example a cap of order $T^{1/4}$ gives order $T^{7/12}$ for large $T$.

The upper proof uses signed pulses and a short recurrence for Markov parameters. The recurrence avoids a factor of $\log T$ in the statistical error. The lower proof separates two ways of learning a hidden response. Changing between ordinary controls pays a switching cost. Exceeding the ordinary range pays an excursion cost. A single bounded disturbance process obscures both kinds of evidence.

## 2. Information, stability and the comparison class

Use times $1,\dots,T$ and zero past. The plant has $x_{t+1}=A x_t+B u_t+w_t$ and $y_t=C x_t+e_t$ with zero initial state. Matrix dimensions are finite and known. The disturbances are bounded and chosen in advance. The learner observes $y_t$, acts and receives the full cost function. We compare to the infimum of counterfactual costs over single admissible linear dynamic controllers, each run from zero against the same disturbances and cost functions. In particular an oblivious choice of all costs is allowed. The upper argument is pathwise after the identification estimate, so it also compares to realized full cost functions chosen during play.

We first specify the arrays used in the upper proof. There is a known baseline controller, zero for a stable open-loop plant. Write $b_t$ for the pair of output and input that this baseline would have produced. Suppose $\|b_t\|\le W$. A learner can inject a vector $v_t$ into the baseline so that the actual pair $z_t=(y_t,u_t)$ satisfies
$$
 z_t=b_t+\sum_{j\ge0}G_j v_{t-j},\qquad G_0\text{ known}.             \tag{2}
$$
The pair $z_t-G_0v_t$ is available before choosing $v_t$. The positive-lag Markov coefficients are $G_j=D F^{j-1} E$ for a realization of order at most $n\ge1$. Use known bounds $K\ge1$, $0<\delta<1$ with
$$
 \|G_j\|_{\rm op}\le K(1-\delta)^j \quad(j\ge0).
$$
We may use a realization with all active poles of modulus at most $1-\delta$. In fact the scalar entries of $\sum_{j\ge1}G_j z^{j-1}$ are rational with common denominator dividing $\det(I-zF)$ and analytic on $|z|<1/(1-\delta)$. Cancel any common excess poles. Equivalently use the minimal realization, or use the scalar recurrences below after removing inactive factors while retaining initial delays. We spell out the latter argument in §3.

Every comparator of interest is assumed to have a representation under (2) by a causal response
$$
 v_t^*=\sum_{j\ge0}M_j^* b_{t-j},\qquad
 \sum_{j\ge0}(j+1)^2\|M_j^*\|_{\rm F}^2\le R^2 .                        \tag{3}
$$
Here $\|\cdot\|_{\rm F}$ is the Frobenius norm. All dimensions, $W,K,1/\delta,R,L$ can enter polynomially in constants. We may increase upper bounds to be at least one. Geometrically decaying comparator responses imply (3) with polynomial parameters. The time series $b$ itself need have no decay or excitation. Below we let $P$ denote a positive polynomial bound in the listed parameters which may increase at each occurrence.

### How a known stabilizer fits

In the open-loop case take $v=u$, $b=(y^{\rm nat},0)$, $G_0 v=(0,v)$ and $G_jv=(CA^{j-1}Bv,0)$ at positive lags. The representation (3) is the disturbance-response representation, using the closed-loop operator from observation disturbance to action. [Simchowitz, Singh and Hazan, §3](https://arxiv.org/pdf/2001.09254v1#page=7) give this reduction.

For a possibly unstable plant, use the following implementation to avoid any need for the given stabilizer to be internally stable in isolation. Let $H_\pi$ map process and observation disturbances to the pair $(y,u)$ under a controller $\pi$, as in [Lemma C.1](https://arxiv.org/pdf/2001.09254v1#page=33). Use $H_0$ for the known baseline in closed loop with the unknown plant. Inject $v=(v^y,v^u)$ by feeding $y+v^y$ to the baseline controller and adding $v^u$ to its command. With $*$ denoting causal convolution,
$$
 z=b+H_0*(Bv^u,v^y)+(-v^y,v^u).                                      \tag{4}
$$
In particular $G_0 v=(0,D_0v^y+v^u)$ for the baseline's direct controller matrix $D_0$. The learner can compute the baseline's provisional command before applying either correction, then update its controller state on the corrected observation. Formula (4) follows by regarding $Bv^u$ as extra process noise and $v^y$ as extra observation noise and subtracting the latter at the physical output.

For the comparator write $b=(y^0,u^0)$ and subtract the baseline plant state from the comparator plant state. The difference is driven by $B(u^\pi-u^0)$ and its observation for the comparator includes $y^0$. Hence
$$
 (y^\pi,u^\pi)=H_\pi*(-B u^0,y^0).
$$
Choose $v^*=(y^0-y^\pi,u^\pi-u^0)$. It feeds the baseline precisely its original observations while giving the plant the comparator's actions. Induction verifies equality of the resulting trajectories. Thus (3) follows when the comparator closed-loop responses have a common geometric bound and $\|B\|_{\rm op}$ is bounded. The same baseline bound gives the decay in (2), with order at most the sum of the plant and baseline state dimensions. These are quantitative stability assumptions. We do not pay the cost of discovering a stabilizer of an arbitrary unstable system.

## 3. Estimating a whole impulse response from a fixed number of lags

There are two separate issues in estimating $G$. Large, well-separated pulses make the first few lags accurate. Summing a fresh error bound for each of $O(\log T)$ measured lags would leave an unnecessary logarithm. The following finite reconstruction uses stability and order.

Choose an integer $k\ge1$ with $(1-\delta)^k\le 1/(4n)$, for instance $\lceil\log(4n)/\delta\rceil$. Suppose the first $2nk$ positive lags are observed with entrywise error at most $\eta$. There is a reconstruction from these data such that
$$
 \|\widehat G_j\|_{\rm op}\le K(1-\delta)^j,\qquad
 D_G=\sum_{j=0}^{T-1}\|\widehat G_j-G_j\|_{\rm op}\le P\eta .            \tag{5}
$$
Use the exact $G_0$. The reconstruction need not know $\eta$.

**Proof.** For a fixed residue $s=1,\ldots,k$ and scalar entry, put $x_i=(G_{s+ik})_{ab}$, $i\ge0$. The generating series is an entry of
$$
 D F^{s-1}(I-z F^k)^{-1}E .
$$
In reduced form its numerator has degree at most $n-1$ and its denominator has degree at most $n$, with constant coefficient one. All surviving inverse roots have modulus at most $(1-\delta)^k$ by the assumed coefficient bound. For an identically zero entry use denominator one. The sum of absolute nonconstant coefficients of the denominator is at most
$$
 (1+1/(4n))^n-1\le\exp(1/4)-1<1/2.
$$
Comparing coefficients gives $x_i=\sum_{j=1}^n c_j x_{i-j}$ for $i\ge n$ with $\|c\|_1\le1/2$, including zero padding. In particular a polynomial generating function causes no difficulty.

Given $y_0,\dots,y_{2n-1}$ fit $a$ with $\|a\|_1\le1/2$ minimizing
$$
 \max_{n\le i<2n}|y_i-\sum_{j=1}^n a_j y_{i-j}|.
$$
This is a linear program with a compact coefficient set. The true recurrence gives objective at most $3\eta/2$. Hence the residual $r_i=x_i-\sum_j a_j x_{i-j}$ has magnitude at most $3\eta$ for $n\le i<2n$. For all $i\ge2n$ it obeys the **true** recurrence with coefficients $c$, since both filters commute and the earliest input index for the true recurrence is $i-n\ge n$. Summing absolute values on any finite prefix starting at $n$ gives
$$
 \sum_{i\ge n}|r_i|\le 3n\eta+\tfrac12\sum_{i\ge n}|r_i|
 \quad\Longrightarrow\quad \sum_{i\ge n}|r_i|\le 6n\eta .
$$
The display means first apply the inequality to finite partial sums, then pass to the limit. Initialize the prediction with the first $n$ data points and continue using $a$. The error now obeys the **fitted** recurrence with forcing $-r_i$. The same finite sum argument bounds its total absolute value by $2(n\eta+6n\eta)=14n\eta$.

Sum over residues and entries. At each lag project the predicted matrix in Frobenius distance onto the operator norm ball of radius $K(1-\delta)^j$. The true matrix belongs to this closed convex set. Projection does not increase the Frobenius error, and the pre-projection Frobenius norm of the error is at most its entrywise absolute sum. This proves (5), uniformly in the length of the reconstructed response. The exponential estimate on the true coefficients is used only through its known envelope. We do not require a separation between distinct poles or a lower bound on a singular value.

## 4. Identification under a peak constraint

Let $D_v$ be the injection dimension. Set $M_0=2RW$, $S_G=K/\delta$, $Q=4(1+S_G)$, and require $U\ge 4(W+Q(1+M_0))$ when capped. Take
$$
 a=\min\{U/Q,T^{1/(p+1)}\},\qquad
 N=\left\lceil(T/a^{p+1})^{2/3}\right\rceil .
$$
Then $a\ge1$ and $r/Q\le a\le r$. Throughout, injections have norm at most $\max\{a,M_0\}$. This ensures $\|u_t\|\le W+S_G\max\{a,M_0\}\le U$ by (2). The same bound covers the comparators by Cauchy and (3).

Choose a spacing $s>2nk$ with $a S_G(1-\delta)^s\le1$, taking the least such integer. In particular $s\le P(1+\log a)$. Starting at time 1, use $N$ pulses in each coordinate, in a fixed order. A pulse in direction $j$ injects $a\sigma e_j$ with independent fair sign $\sigma$. Set the remaining $s-1$ inputs of this group to zero. Include the final group in full. The length is $B_0=D_vNs$. If it exceeds $T$, run the baseline throughout. This costs at most $PT\le P N a^p$ in regret since $T<B_0$ in that case.

At lag $i=1,\ldots,2nk$ after a pulse at time $t$ in direction $j$,
$$
 z_{t+i}=G_i a\sigma e_j+q_{t,i}.
$$
There is no later pulse yet, and $q_{t,i}$ is measurable before the sign conditional on the fixed disturbances. Its norm is at most $W+1$ by the spacing and the geometric bound on all earlier contributions. Average $\sigma z_{t+i}/a$ over the $N$ pulses in that direction. Each entry has mean squared error at most $(W+1)^2/(a^2 N)$ by orthogonality of the martingale differences. The expected maximum absolute error over this fixed finite array is at most $P/(a\sqrt N)$ by bounding it by the Euclidean error. Applying (5),
$$
 \mathbb E D_G\le P/(a\sqrt N).                                       \tag{6}
$$
One can dispense with random signs when $N=1$ since the residual is bounded deterministically. In the uncapped case this gives a deterministic pathwise algorithm.

The total cost difference from any comparator during these groups is at most $P N a^p$. Indeed the cost assumption gives $|c_t(z)-c_t(0)|\le L(1+\|z\|^p)$. On the first $B_0$ rounds,
$$
 \sum_t\|(G*v)_t\|^p\le S_G^p\sum_t\|v_t\|^p\le S_G^p D_v N a^p
$$
by Jensen on normalized kernel norms, allowing a missing mass at zero. The baseline and comparator are bounded. Also $B_0\le PNa^p$. At every later time the total effect of the identification injections is at most one since the last pulse is at least $s$ lags back. This observation lets us use a fixed Lipschitz constant after identification.

## 5. Using the estimates for control

Let $B_0<T$. At every time after identification compute
$$
 \widehat b_t=\operatorname{proj}_{\|x\|\le W}
       \left[(z_t-G_0v_t)-\sum_{j\ge1}\widehat G_j v_{t-j}\right].
$$
This is causal by (2). Reconstruct the same array for all earlier times from recorded inputs and outputs. Clipping does not increase distance to the true baseline. Thus
$$
 \max_t\|\widehat b_t\|\le W,\qquad
 \sum_t\|\widehat b_t-b_t\|\le
 D_G\sum_t\|v_t\|\le D_G(D_v N a+T M_0)\le PT D_G .                    \tag{7}
$$
Here $Na\le2 T^{2/3}a^{(1-2p)/3}\le2T$, and all sums use only available past lags. It is the total baseline error that matters. A large pulse might make the error at one lag large.

Use the ball of radius $R$ in the Hilbert norm $\|M\|_{\mathcal H}^2=\sum_{j=0}^{T-1}(j+1)^2\|M_j\|_{\rm F}^2$. The bound $\sum_j\|M_j\|_{\rm op}\le2\|M\|_{\mathcal H}$ follows from Cauchy. For the current fixed history define the unary convex cost
$$
 V_i(M)=(M*\widehat b)_i,\qquad
 f_t(M)=c_t\left(\widehat b_t+\sum_{j=0}^{t-1}\widehat G_j V_{t-j}(M)\right). \tag{8}
$$
Initialize $M_{B_0+1}=0$. Choose $v_t=V_t(M_t)$, of norm at most $M_0$. After observing $c_t$, take a projected subgradient step on (8) of size $1/\sqrt T$ in the stated Hilbert norm. The history in (8) is held fixed in differentiation. On the radius $R+1$ ball all its arguments are bounded by $P$. Its linear input map has norm at most $2WS_G$, so subgradient norms on the working ball are bounded by $P$. This uses the local Lipschitz bound on a neighborhood and applies also at the boundary. Nonexpansiveness gives movement at most $P/\sqrt T$ per round. Expanding squared distance to any fixed $M$ after projection and using convexity gives
$$
 \sum_{t>B_0}(f_t(M_t)-f_t(M))\le P\sqrt T .                            \tag{9}
$$
The bound is simultaneous for all fixed $M$ and needs no independence between costs and histories.

For a comparator $M^*$, the sum of distances between its true pairs and the arguments of (8) at $M^*$ is at most
$$
 (1+2RS_G)\sum_t\|\widehat b_t-b_t\|+T M_0 D_G .
$$
This follows by expanding the two convolutions and using (3) and (7). The entire past of the comparator, including the pulse times, is included in this comparison. For the learner, first replace $b,G$ by $\widehat b,\widehat G$ in its actual output formula. This costs at most $P T D_G$ in total distance by (7). Next compare the actual input $v_{t-j}$ with $V_{t-j}(M_t)$. For $t-j>B_0$ the distance is at most $2W\|M_{t-j}-M_t\|_{\mathcal H}\le Pj/\sqrt T$. For the earlier inputs it is at most $\|v_{t-j}\|+M_0$. Since $\sum_j j\|\widehat G_j\|_{\rm op}\le K/\delta^2$, the total distance cost of this replacement is at most
$$
 P\sqrt T+S_G(D_v N a+B_0 M_0)\le P(\sqrt T+Na^p).
$$
All actual and surrogate **endpoints** of these comparisons for $t>B_0$ are bounded by $P$, using the last observation of §4. Apply Lipschitz continuity to the endpoints after bounding their distance, so no assumption on an intermediate counterfactual path is needed.

Combining (6)–(9) with the pulse cost gives expected regret at most
$$
 P\left(Na^p+\sqrt T+\frac{T}{a\sqrt N}\right)
   \le P T^{2/3} a^{(p-2)/3}\le P V_p(T,U).
$$
This proves the upper bound. A tail version follows from the same construction. Write $m$ for the number of scalar entries in the first $2nk$ positive lags. For $0<\alpha<1$, Azuma's inequality and a union bound replace the expected maximum error in §4 by
$$
 \frac{W+1}{a\sqrt N}\sqrt{2\log(2m/\alpha)}
$$
with probability at least $1-\alpha$. The remaining bounds are simultaneous on this event, giving regret at most $P V_p(T,U)\sqrt{\log(2m/\alpha)}$. The deterministic version for $N=1$ needs no such factor.

**Access model.** The algorithm can use arrays of length $T$ and a polynomial number of arithmetic operations, projections, finite linear programs and cost subgradient queries. No bit-complexity or fast streaming bound is asserted. A subgradient of $c_t$ is evaluated at the counterfactual argument of (8), which is why full cost feedback is relevant.

## 6. A plant that charges for information

Take $T\ge2$, a scalar input, two states and three outputs. The only unknown is a sign $\sigma\in\{-1,1\}$ in a single entry of $B$. With $u_0=0$, the dynamics are
$$
 x_{t+1}=(\sigma\varepsilon,1)^\top u_t,\qquad
 y_t=(x_{t,1}+e_t,x_{t,2},1).
$$
Here $x_1=0$, $0<\varepsilon\le1/4$ and $|e_t|\le1/4$. This is a linear plant with a constant third measurement disturbance. The state matrix is zero. Even the input-independent output coordinates and the magnitude of the unknown entry may be revealed. Use the single public cost at all times
$$
 c(y,u)=(1+y_1)_+ + |u-y_2| + 2(|u|-1)_+ + ((|u|-1)_+)^p .             \tag{10}
$$
It is convex, nonnegative and $C R^{p-1}$-Lipschitz on each radius $R\ge1$ with a universal constant. For $p=2$ it satisfies Assumption 3 of the question paper. The two comparison policies $u_t=\pm y_{t,3}$ are fixed linear controllers with one-step closed-loop memory and bounded response. In fact their feedback has no effect on their own third input signal. They satisfy the same geometric envelope for all signs and horizons. With baseline zero their response from $b$ uses just its current third coordinate.

Put $l_t=[u_t]_{[-1,1]}$ for the clipped input, $h_t=u_t-l_t$ for the excursion, and $l_0=h_0=0$. Define
$$
 C_T=\sum_{t=1}^T\left(|u_t-u_{t-1}|+|h_t|^p\right).
$$
For the plant with sign $\sigma$, compare to $u=-\sigma$ at every time. Its switching cost totals one. Its first hinge is always on the affine branch. For the learner lower bound the same hinge by that affine function. The linear excursion penalties more than cover any unfavorable $\varepsilon h_t$ in the next cost. Thus the regret relative to the best comparator satisfies, for every trajectory,
$$
 {\rm Reg}_\sigma+1\ge C_T+
      \varepsilon\sum_{t=1}^{T-1}(1+\sigma l_t).                       \tag{11}
$$
The two terms on the right are nonnegative. The use of a public cost is deliberate. Full knowledge of its shape carries no information about the sign.

### Bounded disturbances that mask ordinary motion and large probes

We construct a distribution over disturbances fixed before play. The two sources of noise below are independent and the same law is used under both signs. For $a>0$ let
$$
 \phi_a(z)=\sqrt{15/(16a)}\, (1-z^2/a^2)_+ .
$$
The density is $\phi_a^2$. Direct integration gives $\|\phi_a\|_2=1$ and $\|\phi'_a\|_2^2=5/(2a^2)$. It is continuous and piecewise smooth with square-integrable weak derivative. For two translates of the density a distance $b$ apart the squared Hellinger distance in the convention $1-\int\sqrt{pq}$ is at most
$$
 \min\{1,5 b^2/(4a^2)\} .                                             \tag{12}
$$
Indeed half the squared $L^2$ translation difference of the square roots equals this distance. Use the fundamental theorem of calculus, Cauchy and translation invariance to bound the squared difference by $b^2\|\phi'_a\|_2^2$.

Using the parent map of [Dekel, Ding, Koren and Peres](https://arxiv.org/pdf/1310.2997#page=8), let
$$
 \rho(t)=t-2^{\nu_2(t)},\quad W_0=0,\quad W_t=W_{\rho(t)}+\xi_t,
 \qquad e_t=W_t+\zeta_t ,
$$
where $\nu_2$ counts the factors of two. The $\xi_t$ are independent draws of density $\phi_{1/(8d)}^2$ and the $\zeta_t$ independent draws of density $\phi_{1/8}^2$. The parent deletes one set bit, so every path has depth at most $d$. This gives the required deterministic bound $|e_t|\le1/4$. No conditioning on a small-noise event is needed.

The learner actually observes $e_t+\sigma\varepsilon u_{t-1}$ in its first coordinate. Consider a richer transcript giving its two summands
$$
 Z_t=W_t+\sigma\varepsilon l_{t-1},\qquad
 Y_t=\zeta_t+\sigma\varepsilon h_{t-1}.                                \tag{13}
$$
Their sum reproduces that coordinate. The other two coordinates and cost are determined given past inputs. The learner can simply use the sum, so an upper bound on distinguishability of these richer transcripts suffices. This split is for the information argument only. The physical disturbance sequence is drawn before play independently of the learner's seed. Later actions may depend on its earlier values through the observations.

## 7. An information inequality for arbitrary inputs

Include the learner's independent random seed in the transcript. Conditional on a common history, its past actions coincide when evaluating the two densities. With $Z_0=0$, $l_{-1}=0$, the conditional center of $Z_t$ is
$$
 Z_{\rho(t)}+\sigma\varepsilon(l_{t-1}-l_{\rho(t)-1}).
$$
The conditional center of $Y_t$ is $\sigma\varepsilon h_{t-1}$. The innovations are independent. For the two signs the centers therefore differ by twice the indicated signed offsets. The Hellinger deficit of a product is at most the sum of component deficits. Applying (12) gives the following bound on the conditional deficit $q_t$:
$$
 q_t\le 320\,\varepsilon^2d^2(l_{t-1}-l_{\rho(t)-1})^2+
              \min\{1,320\,\varepsilon^2 h_{t-1}^2\}.                 \tag{14}
$$
The same formula defines conditional kernels even off a sign's support. This matters because a bounded translation experiment can have infinite relative entropy.

For fixed $\nu_2(t)$ the intervals $(\rho(t),t]$ are disjoint. By telescoping, contractivity of clipping, and $|l_i-l_j|\le2$,
$$
 \sum_{t=1}^T(l_{t-1}-l_{\rho(t)-1})^2
    \le 2d\sum_{t=1}^T |u_t-u_{t-1}|.                                \tag{15}
$$
In this argument the step from $l_{-1}$ to $l_0$ has zero cost. The second term in (14) is always bounded by $320\varepsilon^p |h_{t-1}|^p$, using the quadratic estimate for $\varepsilon|h_{t-1}|\le1$ and the cap one otherwise. Under a finite actuator limit it is also at most $320\varepsilon^2 U^{2-p}|h_{t-1}|^p$.

Let $\mathbb P_\pm$ be the laws of the augmented transcripts, $D$ their total variation distance and $\overline C$ the average expected $C_T$ under the two signs. If this expectation is infinite the lower bound follows from (11). Otherwise define
$$
 b_p=
 \begin{cases}
  \min\{\varepsilon^p,\varepsilon^2 U^{2-p}\},& U<\infty,\\
  \varepsilon^p,&U=\infty .
 \end{cases}
$$
We obtain
$$
 D^2\le 1280\left(\varepsilon^2d^3+b_p\right)\overline C .             \tag{16}
$$
To prove it let $p_+,p_-$ denote the prefix densities through time $t-1$ relative to common seed measure and Lebesgue measure. The decrease in affinity from appending the next observations is $\int\sqrt{p_+p_-}\,q_t$. This is at most the average expectation of $q_t$ by the arithmetic-geometric mean inequality. Summing the exact decreases from initial affinity one and using (14)–(15) bounds squared Hellinger distance. Then use $D^2\le 2(1-\int\sqrt{d\mathbb P_+\,d\mathbb P_-})$, which follows by Cauchy applied to the difference and sum of the square roots. In particular (16) requires neither a second moment of the unbounded controls nor a stopping-time truncation.

Average (11) over signs and use $|l_t|\le1$. The two expectations of $l_t$ differ by at most $2D$, so
$$
 \overline{\rm Reg}+1\ge\overline C+\varepsilon(T-1)(1-D).            \tag{17}
$$
Choose
$$
 \varepsilon=c_0 T^{-1/3}\min\{d^{-1}, r^{-(2-p)/3}\},\qquad
 c_0=1/256 .
$$
Then $T\varepsilon^3 d^3\le c_0^3$. If $r=U$, use $T\varepsilon^3 U^{2-p}\le c_0^3$. Otherwise $r=T^{1/(p+1)}$ gives $T\varepsilon^{p+1}\le c_0^{p+1}\le c_0^2$. In either case, if $\overline C\le T\varepsilon$, (16) gives $D\le1/2$. The second term of (17) is then at least $\varepsilon T/4$. If $\overline C>T\varepsilon$ the first term suffices. The lower bound in (1) follows by averaging over bounded oblivious instances. The learner may know the whole family, the cost and the bound on the hidden magnitude.

### A hard instance with constant failure probability

A tail lower bound requires some care because a rare large probe can be very expensive. Use the same $\varepsilon$ and stop the augmented experiment just before taking the first action that would bring the running sum in $C_T$ above $T\varepsilon$. This decision uses only the seed and the prefix through the current observation. Record a stop flag and pad all future observations with identical dummy values. The flag and current candidate action are common functions of that prefix under both signs. The observations through stopping were generated using only actions strictly before the rejected action. Apply the affinity calculation to this stopped experiment. In (15) keep only the intervals for observations actually made. Their cuts use only accepted actions, and the excursions in (14) also use only accepted actions. Consequently (16) holds with $\overline C$ replaced by $T\varepsilon$, and the distance of the stopped laws satisfies
$$
 D^2\le1280(256^{-3}+256^{-2})<1/25 .
$$
Under the natural coupling to the original run, on the event $\mathrm{Reg}_\sigma+1<\varepsilon T/4$ there is no stop by (11). Also $\sigma\sum_{t<T} l_t<0$ since $T-1\ge T/2$. A test guessing the opposite sign of this sum when completed, and guessing arbitrarily on stops and ties, is correct on that event. Its average error under the two signs is at least $(1-D)/2>2/5$. Averaging over the original disturbances and signs yields a deterministic instance on which $\mathrm{Reg}_\sigma+1\ge\varepsilon T/4$ with probability at least $2/5$ over the learner's randomness.

### Why the quantifiers matter

For a fixed $p<2$, the first term of the minimum in (1) is the smaller one whenever $r^{2-p}\ge d^3$. The logarithmic gap therefore disappears for every fixed positive polynomial rate of growth of the input limit, as well as for unrestricted inputs. At $p=2$ this proof gives a logarithmic loss even for unrestricted inputs. The clipped part of the experiment is responsible. The separate innovations for excursions avoid that loss on very large probes.

A lower bound over randomized bounded sequences is a device to exhibit a hard deterministic instance for each learner. It imposes no noise distribution on the control problem. The family has no stochastic excitation in the third observation coordinate and includes no process noise. The full costs need not be strongly convex.

## 8. Which stable controllers?

**A common response radius alone.** Replace (3) by $\sum_j\|M_j^*\|_{\rm op}\le R$. The upper proof still gives
$$
 P\left(V_p(T,U)+\sqrt{T\log(2T)}\right),                              \tag{18}
$$
with a larger fixed cap threshold. Here is a direct way to see this extension. Let $m$ be the number of entries in one response matrix. The entrywise absolute sum over all $T$ relevant matrices is at most $R'=mR$. Use the convex hull of the $2mT$ signed coordinate responses of magnitude $R'$. This contains the required ball. Use $M_0=2R'W$ throughout, adjusting the cap threshold. The earlier estimates use only this magnitude bound and the corresponding $\ell_1$ response bound.

At each exploitation step choose the mean of a distribution on these vertices. At this mean, linearize (8) using a subgradient of the cost on its bounded argument. The value of that linear form without the constant term at any vertex has magnitude at most a fixed $P_1\ge1$, polynomial in parameters, because the induced pair displacement is at most $S_G R'W$. Starting from the uniform distribution, multiply vertex weights by $\exp(-\alpha g)$ and renormalize, where $g$ is that vertex's linear score divided by $P_1$ and
$\alpha=\min\{1,\sqrt{\log(2mT)/T}\}$. For $\alpha\le1$, the normalized one-step log mass increase is at most $-\alpha\langle q,g\rangle+\alpha^2$ by $e^x\le1+x+x^2$ on $[-1,1]$. Lower bounding final mass by each vertex gives the cumulative linear regret bound $P_1(\log(2mT)/\alpha+\alpha T)$, hence also the unary regret bound by convexity and mixing. If $\log(2mT)>T$ the trivial $2P_1 T$ suffices instead. The distribution changes by at most $e^{2\alpha}-1\le(e^2-1)\alpha$ in $\ell_1$ per round by the weight ratios. The corresponding response change in entrywise absolute sum is bounded by $R'$ times this. Thus the movement argument of §5 costs $P T\alpha$ and proves (18). This extends the large-pulse guarantee to the standard radius class with no common rate of tail decay. A cap must still allow the working class used by the learner.

**No common bound at all.** A fixed stable one-dimensional plant may have identically zero state and $y_t=1$ from measurement disturbance. Take the costs $|u_t-\xi_t|$ where $\xi_t$ are independent fair signs fixed before play, revealed with the current cost after the action. Any learner incurs at least one in expectation per round. For every realization a finite impulse response controller on the constant observation with coefficients
$$
 \xi_1,\ \xi_2-\xi_1,\ \ldots,\ \xi_T-\xi_{T-1}
$$
has $u_t=\xi_t$ through $T$. Its shift register is nilpotent. Thus comparison with all stable linear dynamic controllers of unrestricted order and gain can force linear regret even for globally Lipschitz costs and a known plant. This construction does not belong to one fixed uniformly bounded response ball. The quantitative restriction in [Definition 2.3](https://arxiv.org/pdf/2001.09254v1#page=6) is essential when interpreting the question.

## 9. Comparison with the literature

[Simchowitz, Singh and Hazan, Theorems 2–5](https://arxiv.org/pdf/2001.09254v1#page=9) already give the $T^{2/3}$ upper exponent with unknown dynamics in their general cost class. Their Theorem 5 adds curvature and noise assumptions for the faster guarantee. The [Hazan and Singh text, Chapter 10, PDF pp. 117–123](https://arxiv.org/pdf/2211.09619v1#page=121) explains the identification tradeoff and the use of estimated Markov operators directly. The frozen reference to PDF pp. 57–58 instead points to stabilizability. [Sun, Newman and Hazan](https://arxiv.org/pdf/2305.15352#page=1) study bandit loss feedback, quadratic problems and semi-adversarial disturbances. Here the cost function is available after acting and need not be strongly convex. [Minasyan et al.](https://arxiv.org/pdf/2202.07890#page=8) allow time-varying dynamics. The unknown plant in the lower bound here stays fixed.

Identification with large actions is an established idea. [Chen and Hazan, pp. 3 and 8](https://arxiv.org/pdf/2007.06650v3#page=8) inject large controls in a black-box problem with observed states and strong controllability. We use quantitative stability to separate the pulses, estimate the input-output response directly, and make their price depend on the growth of the loss. The recurrence in §3 is an application of finite-dimensional linear system theory. Its role is to get a bound on the entire impulse-response error with polynomial constants. The disturbance-response parametrization, online convex optimization with memory and the known-stabilizer setting have direct precedents in [Simchowitz et al., §§3–5 and Appendix C](https://arxiv.org/pdf/2001.09254v1#page=34). [Xu](https://arxiv.org/pdf/2607.13029#page=1) obtains the square-root times logarithmic-factor guarantee for a full response ball in a known system. Section 8 gives an unknown-plant extension under the stated identification and cost assumptions.

[The multiscale walk of Dekel, Ding, Koren and Peres](https://arxiv.org/pdf/1310.2997#page=8) underlies the switching term of the lower bound. [Gan, §4](https://arxiv.org/pdf/2611.29438#page=18) sharpens that argument for bounded discrete bandit losses using clipping. The clipped-feedback argument would need care here. The learner observes the physical output including its response to arbitrary inputs. In (13) we instead split that signal into two conditional translation experiments and use smooth bounded innovations. This handles large continuous actions directly. The logarithm in (1) is not claimed optimal.

The proposed contribution is the relation among the loss growth, peak size and attainable exponent in this information model. The distinction between global Lipschitz loss and Assumption 3 is part of the answer. Human technical review and priority remain pending.
