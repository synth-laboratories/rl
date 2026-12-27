# Rank can collapse, recover or oscillate as values approach the optimum

There is no function of update count, replay ratio, target rate, discount and width alone that gives the expected effective rank in FRL-793. Even adding the MDP and initial feature singular values leaves essential information missing. There is also no universal regularizer that can deliver the requested pair of guarantees without hypotheses on data and architecture.

We give an exact dynamics and three more specific results.

* The control examples have complementary behavior. With noisy replay the values can converge almost surely even at **constant step size**, precisely while the action feature disappears. A change in the optimal action then incurs a delay with an explicit leading constant. With biased replay the critical regime exhibits recurrent recovery and a square-root delay law, even as the expected rank tends to one. In another example the optimal values are approached geometrically while the greedy action and the effective rank at $\delta=0.01$ switch forever. Changing an arbitrarily large odd replay count to the next even one removes the oscillation at target copies. In a third control problem, **every positive even count** can stabilize a strictly suboptimal policy. We solve the basin and parity problem and give a sharp criterion for lasting correction by replay scheduling.
* We compute the **minimum asymptotic cost of rebalancing** in the noisy example and a sharp necessary and sufficient uniform scale in a family of output-preserving normalizations for general finite control. Rank preservation can be incompatible with convergence at a fixed noisy step. We give finite-time bounds and a diminishing-step alternative.
* For a fully shared two-layer ReLU network we prove a different sufficient result. A sufficiently scaled, well-conditioned initialization permits ordinary updates of **both** layers, including changes of activation pattern, with no further penalty. We give a finite-time guarantee for arbitrarily long replay epochs, moving parameter targets, arbitrary greedy switches and nonnormal transitions. The scale order in reward magnitude is necessary in the uniform initialization problem.

## 1. What rank measures

Write $p=1-\delta$ with $0\le\delta<1$, and use the singular-value **sum** as in [Kumar et al., Section 3](https://arxiv.org/pdf/2010.14498v2#page=3). Let $s_1\ge\cdots\ge s_d\ge0$ be the singular values, including zeros up to the number of columns. For a nonzero feature matrix $\Phi$, define
$$
G_j(\Phi)=\sum_{i\le j}s_i-p\sum_{i=1}^d s_i,\qquad
r(\Phi)=\min\{j:G_j(\Phi)\ge0\}.
$$
We use $r(0)=0$ by convention. With at most $n$ independent rows, $r\le\lceil p\min(n,d)\rceil$ by averaging. A prescribed lower bound $r_0$ exceeding this number is impossible. Counts and weights of duplicate rows matter. Throughout, unless stated otherwise, the rank probe has one row per state-action pair. A different multiset is handled by forming its actual feature matrix, including repeated rows.

For a finite discounted MDP let $Tq$ denote the expected reward plus $\gamma$ times the expectation of the next maximum, $0\le\gamma<1$. The inequality $|\max u-\max v|\le\|u-v\|_\infty$ makes $T$ a sup-norm $\gamma$-contraction with unique fixed point $Q^*$. Sampling an action, maximizing over actions inside a target, and measuring the feature spectrum are three different operations. Off-policy replay can weight the three very differently.

**Obstructions.** If data are missing for an absorbing action with unknown reward, two laws can agree on all observations and have different $Q^*$. Likewise a representation forced to identify two pairs cannot fit arbitrary distinct optimal values. With self-loops, zero rewards and one action per state, any feature matrix and zero readout are stationary for ordinary squared-error semi-gradients with synchronized zero predictions. All ranks achievable by nonnegative features can therefore persist at the same hyperparameters. Even the same initial feature matrix is insufficient. With two one-hot inputs, diagonal positive activations of one and strictly negative off-diagonal preactivations, select the first row once with learning rate $\eta=1/2$. With zero readout the features do not change. With readout $(1,0)$ and hard-initialized target, the first activation becomes $1-(1-\gamma)/2$. For $\gamma=1/2$ the leading mass is $4/7$ instead of $1/2$, crossing for example $p=0.55$. There is no randomization needed to refute an expectation law.

### 1.1 The source kernel argument has a limitation

[Theorem 4.1](https://arxiv.org/pdf/2010.14498v2#page=6) and [Theorem C.1](https://arxiv.org/pdf/2010.14498v2#page=26) concern a reward-to-value factor. Their printed comparison to the ratio of singular values of $S$ fails even at positive times with distinct, strictly positive eigenvalues. Take $G=I$, regularization one, so the kernel fit uses $A=I/2$, and take $\gamma=1/2$ with symmetric stochastic
$$
P=\begin{pmatrix}5/8&3/8\\3/8&5/8\end{pmatrix}.
$$
Then $S=\gamma P A$ has eigenvalues $1/4,1/16$. For every positive number $k$ of terms in $M_k=\sum_{j=0}^{k-1}S^j$, its smaller-to-larger ratio is at least $3/4$, exceeding $1/4$. This discrepancy survives shifting the time index.

The PSD monotonicity conclusion itself has a simple justification. In a fixed nonnegative eigenbasis the sums $m_k(x)=\sum_{j<k}x^j$ are increasing in eigenvalue, and $m_{k+1}(x)/m_k(x)=1+x^k/m_k(x)$ is nondecreasing on $x\ge0$, by dividing through by $x^k$ for positive $x$. Thus every normalized upper prefix mass is nondecreasing by cross multiplication between prefix and suffix. For normal matrices in general, even a contraction can oscillate in threshold rank. For $S$ equal to $a$ times the two-state swap (realizable by splitting $a$ into scalar fit shrinkage and discount), $0<a<1$, the two eigenvalues are $\pm a$. At $p=(1+a)/2$ the leading mass of $M_k$ is exactly $p$ for positive even $k$ and strictly less for odd $k$, from the two geometric sums. This is compatible with monotonicity on a subsequence. Neither argument yields the rank of a learned ReLU feature matrix.

The deep-linear analysis uses the rank-penalized endpoint model in [Equation (5)](https://arxiv.org/pdf/2010.14498v2#page=7). We make no such assumption. The finite dynamics below are obtained from backpropagation.

## 2. Exact finite-width dynamics

Use features $\Phi_{ij}=[x_i^\top U_j]_+$, with $U_j$ a hidden weight vector (biases can be included in $x_i$), and $q=\Phi w$. At a zero preactivation choose derivative zero for the discrete updates. At step $k$ put all prediction errors in an input vector $e$, with sign **target minus prediction**, already multiplied by the step size and batch weights. Targets may be empirical expectations or individual transitions with a maximum taken on the current target network. Multiple occurrences of one input are summed for the update. Use the old parameters for both gradients. If $Z=XU$, $L=XX^\top$ and $B_{ij}=1_{\{Z_{ij}>0\}}$, the exact state recursion is
$$
Z'=Z+L[B\odot(e w^\top)],\qquad
w'=w+\Phi^\top e,\qquad \Phi'=[Z']_+. \tag{1}
$$
For a parameter copy or Polyak average, $\bar Z'=(1-\tau)\bar Z+\tau Z'$ and similarly for $\bar w$. Predictions are recomputed as $[\bar Z']_+\bar w'$. We allow $\tau=0$ between refreshes. Retaining the preactivations rather than just $\Phi$ is essential for gates that can return. One can include extra rows with zero error to cover every possible target input. In a deeper feedforward net apply the same chain rule layer by layer. If $H_0=X$, $Z_j=H_{j-1}U_j$, $H_j=[Z_j]_+$ and the last hidden layer is $l$, use $D_l=B_l\odot(e w^\top)$, $D_j=B_j\odot(D_{j+1}U_{j+1}^\top)$ and $U_j'=U_j+H_{j-1}^\top D_j$. Recompute the forward pass.

Here are spectral versions of the recursion. For a single sampled input $i$, set $c=(\Phi_{i,:})^\top$ (the transpose of row $i$), $M=\Phi^\top\Phi$, $D=\Phi'-\Phi$. Then
$$
M'=M+\Phi^\top D+D^\top\Phi+D^\top D .
$$
For orthogonal inputs only row $i$ changes, including **all** clipping events on it. With new row transpose $c'$,
$$
\det(tI-M')=\det(tI-M)\det\left(I_2+
   \operatorname{diag}(1,-1)[c,c']^\top(tI-M)^{-1}[c,c']\right). \tag{2}
$$
Indeed $M'=M-cc^\top+c'c'^\top$ and the determinant identity follows by block elimination. Evaluate away from the old eigenvalues and extend as a polynomial after clearing cancellations. This retains multiplicities even when a direction disappears. Take square roots of the ordered roots and apply $G_j$. The update can be effected using the old spectral decomposition and projections of two rows, without postulating a rank penalty. For a specified finite replay law even with adaptive probabilities, the exact expected rank is the sum over histories of the resulting rank times the product of their conditional probabilities. This recursion can be expensive. Its state generally cannot be reduced to the singular values.

**Gradient flow.** Use locally absolutely continuous parameter paths satisfying the semi-gradient equations almost everywhere. A multiplier in $[0,1]$ at a zero preactivation is allowed. On each interval use (1) with increments replaced by rates, with $e$ now the weighted target errors per unit time, and $\dot\Phi=B\odot\dot Z$ almost everywhere. Indeed an absolutely continuous scalar has derivative zero almost everywhere on its zero set. The rate of its positive part therefore has that form even for boundary dwelling. A right derivative at an isolated zero, when the preactivation has right derivative $v$, is $[v]_+$. For a continuous target lag use $\dot{\bar U}=\kappa(U-\bar U)$ and the analogous readout equation, or hold and copy. The spectral conclusions apply to each solution and do not presume uniqueness for a discontinuous gate rule.

For $1\le j\le\min(n,d)$ take the set $\mathcal M_j(\Phi)$ of maximizing pairs of orthonormal $j$-frames $A,B$ in the variational identity
$$
S_j(\Phi)=\sum_{i\le j}s_i=\max_{A,B}\operatorname{tr}(A^\top\Phi B).
$$
To see the identity, expand in singular vectors, bound each cross inner product of projected vectors by the average of their squared lengths, and use that those weights are at most one and sum to at most $j$. Leading singular frames attain equality. At any time with a right matrix derivative,
$$
\partial_+S_j=\max_{(A,B)\in\mathcal M_j(\Phi)}
 \operatorname{tr}(A^\top\partial_+\Phi B).
$$
A current maximizer yields the lower bound, and any sequence of future maximizers has a convergent subsequence by compactness, with limit a current maximizer, yielding the upper bound. The functions are Lipschitz in the matrix, so along the path one can also integrate their almost-everywhere derivatives. Taking $G_j=S_j-pS_{\min(n,d)}$ gives the evolution including repeated singular values. Rank changes by the threshold test on the resulting continuous gaps, with equality counted on the lower-rank side. A zero derivative alone does not decide a tangential crossing.

### 2.1 An exactly solvable nonlinear subsystem

For one-hot inputs take a square hidden matrix with strictly negative off-diagonal entries, positive diagonal $a_i$, and output weights $w_i$. In this network all weights can be trained. A single observed row has prediction $q=aw$. Suppress its index. With target $y$, write $u=\eta(y-q)$. Until a gate is killed,
$$
a'=a+u w,\qquad w'=w+u a,\qquad
d'=d(1-u^2),\qquad q'=q+u\sqrt{d^2+4q^2}+u^2 q,\qquad
d=a^2-w^2. \tag{3}
$$
If the new preactivation is nonpositive, use zero as that feature and prediction, keeping the updated readout. For these inputs the gate then stays dead with the stated derivative choice. Off-diagonal entries stay negative. All identities before clipping follow by expansion. For $d>0$, $|u|<1$ ensures $a'>|w'|$. For $d=0$ and $w=a>0$ the same equality of weights persists while $1+u>0$. With $d\ge0$ in the active regime the singular values are exactly the sorted
$$
A_d(q)=\sqrt{(d+\sqrt{d^2+4q^2})/2}.
$$
Thus (3) gives an exact effective-rank recursion driven by ordinary nonlinear SGD and actual moving targets. It exposes a cumulative multiplicative effect of replay.

For gradient flow, on an active row in its own training time, $\dot a=(y-q)w,\ \dot w=(y-q)a$. Hence $\dot d=0$ and $\dot q=\sqrt{d^2+4q^2}(y-q)$. This conservation is related to the general [homogeneous layer balancing result of Du et al.](https://proceedings.neurips.cc/paper/2018/file/fe131d7f5a6b38b23cc967316c13dae2-Paper.pdf). For $d>0$ no gate can die. A fixed target epoch admits an explicit solution. Put $v=w/a$ and let $y\ne0$. The equation $\dot v=y(1-v^2)-dv$ has roots
$$
v_\pm=\frac{-d\pm\sqrt{d^2+4y^2}}{2y}.
$$
Then $(v-v_+)/(v-v_-)$ equals its initial value times $\exp(-t\sqrt{d^2+4y^2})$, by differentiation. Here $|v_-|>1$. Recover $a=\sqrt{d/(1-v^2)}$ and $q=dv/(1-v^2)$. For $y=0$ simply use $v(t)=v(0)e^{-dt}$. Different row exposures and hard or soft parameter copies can be composed exactly. With a continuously moving target the same scalar ODE holds with $y(t)$.

## 3. A noisy action disappears as its value converges

Take one state and two actions, $0<\gamma<1$, and a fixed $c>1$. The first action has reward $(1-\gamma)c$ and exact prediction $c$ from the start, with a fixed positive activation $H$. The other has reward $-\gamma c+Y$ where $Y=\pm1$ with equal probability. Both return to the same state. We can replay from a balanced store with independent draws with replacement. Both actions may be replayed, but index $k$ counts visits to the second. Use initial online and target copies equal. The first action remains exact. For the second take $a_0=1,w_0=0$ and deterministic step sizes $0<\eta_k\le1/8$.

Here is the invariant verifying the claimed targets. As long as the first action is greedy, $y=Y$ on the second. If $0<d\le1$, $|q|\le1$, then $|u|\le1/4$ and (3) is a convex average of $q$ and $Y$ with coefficient
$$
\alpha=\eta\,[a^2+w^2+\eta q(Y-q)]\in(0,1).
$$
The bracket is at least $(1-\eta)(a^2+w^2)$ since $2|q|\le a^2+w^2$ and at most $\sqrt5+2\eta$. Thus the invariant holds for every hard copy schedule. It also holds with parameter averages when those averages keep the second target prediction below $c$, for instance $c=2$ since $a^2\le(1+\sqrt5)/2$, $|w|\le1$ on each online iterate. With the specified actions the policy transition on action values has identical rows $(1,0)$, hence is nonnormal. The optimal predictions are $(c,0)$.

Define the accumulated quantity
$$
L_N=\sum_{k<N}-\log(1-\eta_k^2).
$$
It is comparable to $\sum_{k<N}\eta_k^2$. If environment round $t$ supplies $\sigma_t$ such visits at common length $\alpha_t$, its contribution is $-\sigma_t\log(1-\alpha_t^2)$.

**Noise law.** Almost surely, if $L_N\to\infty$, then
$$
q_N\to0,\qquad \frac{\log d_N}{L_N}\to-1,\qquad
\frac{\log a_N}{L_N}\to-\tfrac12. \tag{4}
$$
For any $0<\delta<1$ the effective rank is eventually one. This includes a constant step size. If instead $L_\infty<\infty$ and $\sum\eta_k=\infty$, then $q_N\to0$ and $a_N\to\sqrt{d_\infty}>0$ almost surely. Whether the latter is large enough for a specified threshold is decided by the two masses. In particular
$$
d_\infty\ge\prod_k(1-4\eta_k^2)>0.
$$
One can guarantee rank two for $\delta<1/2$ by choosing $H=1$ and a sufficiently small total squared-step budget, for the eventual rank. Both stochastic regimes can be compared with the same MDP, width and initialization.

**Proof.** For $d>0$ define
$$
s=\tfrac12\log\frac{a+w}{a-w},\qquad
a=\sqrt d\cosh s,\quad w=\sqrt d\sinh s .
$$
Then $s'=s+\operatorname{arctanh}u$. The mean value theorem gives
$$
s_{k+1}=s_k+Y_k\operatorname{arctanh}\eta_k-b_k\eta_k q_k,
\qquad 1\le b_k\le16/15 .
$$
The last term points toward zero and has absolute size at most $2/15$. Let $M_N$ be the partial sum of the centered sign terms. On any positive excursion of $s$, its increase after the initial crossing is bounded above by the corresponding increment of $M$. Apply the same argument to $-s$ on a negative excursion. Since one step of $s$ is bounded by $\operatorname{arctanh}(1/4)$,
$$
|s_N|\le |s_0|+\operatorname{arctanh}(1/4)+2\max_{j\le N}|M_j|.
$$

For $L_N\to\infty$, $M_N=o(L_N)$ almost surely. The same holds for the sum of centered increments of $\log d$, since these increments before centering are $\log(1-\eta_k^2(Y_k-q_k)^2)$ of magnitude $O(\eta_k^2)$. In both cases conditional variances are bounded by a constant times $L_{k+1}-L_k$. Divide the differences by $1+L_{k+1}$, use summable variances by integration of $(1+x)^{-2}$, then martingale convergence and Kronecker's lemma. This also gives $\max_{j\le N}|M_j|=o(L_N)$. Conditional Jensen bounds the drift of $\log d$ above by $\log(1-\eta_k^2(1+q_k^2))\le\log(1-\eta_k^2)$. Therefore $\log a_N\le-L_N/2+o(L_N)$, which forces $q_N\to0$ since $|w|<a$. Now the realized increment of $\log d$ differs from $\log(1-\eta_k^2)$ by $O(\eta_k^2|q_k|)$ uniformly. Summation gives (4).

For finite $L_\infty$, $M_N$ converges almost surely, $s_N$ is bounded, and (3) gives the product lower bound on the decreasing $d_N$. The deterministic drift size is at least $\eta_k d_\infty |s_k|$ since $q_k=d_k\sinh(2s_k)/2$. Outside every interval $(-\epsilon,\epsilon)$ the drift toward zero is nonsummable if the iterate stays there on one side. But the martingale tail oscillation tends to zero, and the individual steps tend to zero. Thus the interval is entered arbitrarily late. No excursion from inside can reach $2\epsilon$ in absolute value at sufficiently late times, by the one-sided drift and the vanishing tail oscillation. This proves convergence.

Noise-induced balance is known in the study of rescaling symmetries, for example [Ziyin, Li and Ueda](https://arxiv.org/pdf/2308.06671) and [Ziyin et al.](https://arxiv.org/pdf/2402.07193). Equation (4) concerns actual discrete noisy visits, including the rank consequence and the following control delay.

### 3.1 Cost of changing the greedy action

At visit $N$ in the divergent regime change the second reward to the deterministic $B-\gamma c$, $B>c$, keep the first reward and use hard target copies and a constant new step $\lambda>0$ with $\lambda(B+1)<1$. Initialize the new target from the current network. Count visits until the second prediction first reaches $c$ or higher. The changed MDP favors the second action. Until this crossing the first prediction stays at $c$, every new target for the second is $B$, and even an arbitrarily long hard hold gives the same result. Almost surely
$$
\frac{T_N}{L_N}\ \longrightarrow\ \frac{1}{2\log(1+\lambda B)} . \tag{5}
$$
To prove it put $P=a+w$, $M=a-w$. Initially $\log P=-L_N/2+o(L_N)$ and likewise for $M$, by the proof of (4). At a new visit $P$ is multiplied by $1+\lambda(B-q)$ and $M$ by $1-\lambda(B-q)$. Since $q=(P^2-M^2)/4$ increases until crossing, both factors stay positive, $M$ never increases and $P$ grows at least geometrically. Fix a small level $b\in(0,c)$. Until first hitting $b$, eventually $-b\le q<b$, so the log growth of $P$ is bracketed by $\log(1+\lambda(B\pm b))$. At that first hit $P$ is bounded above and bounded away from zero by constants depending on $b$, using the one-step overshoot bound and $M=o(1)$. The remaining steps cost at most a constant depending on $b,c,B,\lambda$ because $P$ grows at least by the factor $1+\lambda(B-c)$. Let $b$ decrease to zero to obtain (5).

### 3.2 How much correction is necessary?

Consider post-step positive rescalings of the second channel preserving its new prediction, keeping positive imbalance $d$, with the first channel unchanged. For a legal raw step define the log cost of increasing imbalance as
$$
\left[\log\frac{d_{k+1}}{d_k(1-\eta_k^2(Y_k-q_k)^2)}\right]_+ .
$$
This measures multiplicative repair of the conserved quantity of flow. We allow rescaling a positive hidden activation even at zero output. For $0<\delta<1/2$, suppose $q_k\to0$ and rank two persists eventually. Then $a_k$ stays between two finite positive constants since
$$
\frac{\delta}{1-\delta}H<a_k<\frac{1-\delta}{\delta}H .
$$
So $d_k=a_k^2-q_k^2/a_k^2$ is eventually bounded away from zero. Summing the signed log changes telescopes. On a divergent $L_N$ the cumulative cost is at least $L_N+o(L_N)$, by the same realized log estimate as in (4). No independence is needed for this lower bound. It suffices that the raw steps eventually have $|u|<1$, which convergence ensures here.

With persistent noise at fixed step size there is a stronger impossibility. Under the same rank hypothesis the update $q'-q=u(a^2+w^2)+u^2 q$ cannot tend to zero if $q\to0$, since $|u|\to\eta>0$ and $a$ is bounded below. An output-preserving rescaling does not change this increment. Thus no such rule realizes both objectives in that protocol.

For steps $\eta_k=(k+1)^{-\alpha}/8$, $0<\alpha\le1/2$, take $H=1$ and restore $d=1$ after every raw update. The input invariant in Section 3 still holds. We show below that $q_k\to0$ almost surely. Then $a_k\to1$, so rank two holds eventually for every fixed $\delta<1/2$. The signed corrections are all nonnegative, and the telescoping identity gives cumulative cost $L_N+o(L_N)$. This is a matching upper bound for this cost. The high action's fixed activation $H=1$ is feasible by taking its readout equal to $c$.

### 3.3 A phase transition under biased or correlated replay

The fixed-step problem has a finer answer. Even the equality case depends on **the order of replay**, at the same limiting reward frequencies. At one critical bias, independent visits make the effective rank converge in probability to one while both ranks recur almost surely. The time needed to change the greedy action grows on the scale $\sqrt N$, with a nondegenerate limit distribution.

Use the same two actions, hard target copies and $H=1$. In Sections 3.3 and 3.4 fix $0<\delta<1$ for rank convergence to one, and $0<\delta<1/2$ for recurrence of both ranks. At $\delta=0$ the activation stays strictly positive at every finite time, so the rank stays two. Keep $\eta\in(0,1/8]$ constant. Allow **any** sign sequence with empirical mean tending to $\mu$, where $0\le\mu<1$. With an underlying law of this mean the optimal second prediction is $\mu$. For example the data can be independent with this bias, a fixed balanced buffer replayed without replacement in arbitrary orders each epoch when $\mu=0$, or a deterministic schedule. Statements about such schedules concern the data path and the MDP with the specified mean. The invariant above uses only $|Y|=1$ and still holds. Index signs from $j=0$.

Put
$$
b=\tfrac12\log\frac{1+\eta}{1-\eta},\quad
\ell=-\tfrac12\log(1-\eta^2),\quad
\mu_c=\ell/b,\quad
S_n=\sum_{j<n}\log(1+\eta Y_j),\qquad g=b\mu-\ell.
$$
Thus $0<\mu_c<1$ and $S_n/n\to g$. With $P_n=a_n+w_n$ and $M_n=a_n-w_n$, there are path-dependent $K,\alpha>0$ such that
$$
M_n\le K e^{-\alpha n},\qquad
P_n^2\asymp\frac{\exp(2S_n)}{1+\sum_{j<n}\exp(2S_j)}. \tag{5a}
$$
The comparison uses finite positive factors uniform in $n$ on the given path. In particular
$$
-\log P_n=\max_{0\le j\le n}S_j-S_n+O(\log(n+2)).
$$
For the nonlinear discrete updates these formulas give the following classification.

* If $\mu<\mu_c$, then $\log a_n/n\to g<0$, the rank falls to one and $q_n\to0$. This is convergence to the correct value precisely at $\mu=0$. With the post-change task in Section 3.1 the delay satisfies $T_n/n\to -g/\log(1+\lambda B)$.
* If $\mu=\mu_c$, (5a) characterizes convergence of $q_n$ to zero by decay of its right-hand ratio. For bounded discrepancies $\sum_{j<n}(Y_j-\mu)=O(1)$, one gets $a_n\asymp n^{-1/2}$ and $q_n\asymp n^{-1}$. Such a sequence exists by taking the number of positive signs through the first $n$ visits to be $\lfloor n(1+\mu)/2\rfloor$. Its delay is $\log n/(2\log(1+\lambda B))+O(1)$. Independent visits with the same limiting frequencies behave quite differently, as proved below.
* If $\mu>\mu_c$, $P_n$ has positive limsup. In both this regime and at equality the delay is sublinear in $n$. No path in these two regimes converges to the positive optimal prediction.

The underlying pair of log growth rates at the origin is familiar from [Ziyin et al., Appendix B.5](https://arxiv.org/pdf/2303.13093#page=22), which studies the quadratic saddle expansion. [Chen et al.](https://arxiv.org/pdf/2306.04251) study stochastic collapse including sufficient conditions in stochastic gradient flow. Here the two factors interact through the full prediction at each discrete visit. We need global estimates, especially when the leading log growth rate vanishes.

**Exponential decay of imbalance.** Put $A_n=-\log d_n$, so
$$
A_{n+1}-A_n=-\log(1-\eta^2(Y_n-q_n)^2)\ge\eta^2(Y_n-q_n)^2 .
$$
Call a step good if $|Y_n-q_n|<1/2$. Every other step pays at least $c_0=\eta^2/4$. Two consecutive good steps cannot have opposite signs. The first update moves the prediction toward that step's target, leaving it of the same sign and magnitude above $1/2$. Since both signs have positive limiting frequencies, $A_n\to\infty$.

In fact $A_n$ grows at least linearly. At a good positive step, $P_n^2-M_n^2=4q_n>2$, hence $M_n<e^{-A_n}$. At a good negative step the roles reverse. Each factor grows by at most $e^L=1+2\eta$ per step. Thus two consecutive members of the good subsequence with opposite signs, the first at time $i$, have at least $A_i/L-1$ bad steps between them.

Fix $0<\epsilon<c_0/(2L)$ and take $m=\lfloor(1+\epsilon)n\rfloor$. In $[n,m)$, each sign occurs at least $c_1 n$ times for all large $n$, for some $c_1>0$, by subtracting prefix counts. If one sign has no good step there, the cost is at least $c_0 c_1 n$. Otherwise an opposite pair of consecutive good steps occurs inside. For $A_n\ge 2L$ this proves
$$
A_m\ge A_n+\min\{c_0 c_1 n, (c_0/(2L)) A_n\}.
$$
Start sufficiently late with $A_n/n>0$. Along the resulting geometric sequence the ratio stays above the smaller of its initial value and $c_0 c_1/\epsilon$, by induction. Monotonicity between these indices proves the assertion.

**Suppressing the second factor.** When $M_j\ge P_j$ we have $q_j\le0$, so $M_{j+1}\le M_j(1-\eta Y_j)$. Otherwise $M_{j+1}\le e^L e^{-A_j/2}$. Use the latter estimate at the last such index before $n$, if any, and the former estimate thereafter. The prefix sums of $\log(1-\eta Y_j)$ are $-(\ell+b\mu)n+o(n)$, with maximum absolute prefix error through $n$ also $o(n)$. The two estimates therefore give $\log M_n\le-\alpha n+O(1)$ for some $\alpha>0$.

**The exact nonlinear correction.** Set $c_j=\eta/[4(1+\eta Y_j)]$, $U_j=1+c_j M_j^2$ and $x_j=c_j P_j^2/U_j$. Then
$$
P_{j+1}=P_j e^{S_{j+1}-S_j} U_j(1-x_j).
$$
Both $P_j,M_j$ are uniformly bounded by (3) and the value box, and $1-x_j$ is uniformly positive since the raw multiplier is at least $1-2\eta$. Set $W_j=e^{2S_j}/P_j^2$. Exact inversion gives
$$
W_{j+1}=U_j^{-2}W_j+
   \frac{c_j(2-x_j)}{U_j^3(1-x_j)^2} e^{2S_j}.
$$
The coefficient in the second term is bounded above and below by positive constants depending only on $\eta$. Since $\sum_j M_j^2<\infty$, the product of all $U_j^{-2}$ is positive. Starting with $W_0=1$ proves (5a). Even **without** a frequency hypothesis the upper estimate on $W_n$ holds with a path-independent constant. Comparing the sum to its largest term gives the log estimate, since the final increment of $S$ is bounded.

It follows that $\log P_n/n\to\min(g,0)$. For $g<0$ both factors decay exponentially, so that $\sum|q_j|<\infty$. Taking logs in $M_{j+1}=M_j(1-\eta Y_j+\eta q_j)$ now gives $\log M_n/n\to-\ell-b\mu$. This proves the activation rate. At $g\ge0$ the second factor is exponentially smaller than the first. If $g>0$ and $P_n\to0$, then $q_n\to0$, so averaging log increments would give rate $g>0$, impossible. In all regimes convergence of $q_n$ to any nonzero value is impossible. A sign opposite to that value occurs infinitely often, and the update gain from Section 3 is then bounded below by $\eta(1-\eta)2|q_n|$.

**Oscillations within the critical power law.** When $S_n$ stays bounded, $W_n\asymp n$ for large $n$, $x_n=O(1/n)$, and $U_n-1$ is exponentially small. The inversion formula gives
$$
W_n=2\sum_{j<n}c_j e^{2S_j}+O(\log(n+2)).
$$
Now $e^{2S_{j+1}}-e^{2S_j}=(2\eta Y_j+\eta^2)e^{2S_j}$ and $4c_j=\eta(1-\eta Y_j)/(1-\eta^2)$. Summing and using $q_n=(P_n^2-M_n^2)/4$ yields
$$
q_n\sim \frac{1-\eta^2}{\eta(2+\eta^2)}
              \frac{e^{2S_n}}{\sum_{j<n}e^{2S_j}}.
$$
In the floor-count example let $p_+=(1+\mu_c)/2$. Then $S_n=-2b\{np_+\}$, with braces denoting fractional part. For irrational $p_+$ the denominator divided by $n$ tends to $(1-e^{-4b})/(4b)$ by equidistribution. For rational $p_+$ use the average over one period. For instance at $\eta=1/8$, $p_+=\log(8/7)/\log(9/7)$ is irrational by prime factorization, so the unadjusted $nq_n$ has a nontrivial interval of accumulation points.

**A uniform delay estimate.** In the post-change phase, independent of how the first $n$ signs were ordered,
$$
T_n=\frac{-\log P_n}{\log(1+\lambda B)}+O(1). \tag{5b}
$$
Before the hit, $P$ increases by factors at least $1+\lambda(B-c)$ and $M$ decreases by factors at most $1-\lambda(B-c)$. At the hit $2\sqrt c\le P\le (1+\lambda(B+1))\sqrt{4c+M_n^2}$. Hence the sum of the post-change $P^2+M^2$ over pre-hit steps is bounded uniformly by two geometric sums. The difference between accumulated log growth of $P$ and $T_n\log(1+\lambda B)$ is bounded by a constant times the corresponding sum of $|q|$, proving (5b).

### 3.4 Critical replay and the window of width $N^{-1/2}$

For each $N$ use independent signs of mean $\mu_N=\mu_c+\theta/\sqrt N$ through time $N$, with $\theta$ fixed and $N$ large enough. Set $\sigma=b\sqrt{1-\mu_c^2}$, let $W$ be standard Brownian motion and define
$$
Z(t)=\sigma W(t)+b\theta t,\qquad
F(t)=\max_{0\le u\le t}Z(u)-Z(t),\qquad 0\le t\le1 .
$$
With linear interpolation of the grid values, there is joint weak convergence in the uniform topology,
$$
\left(\frac{-\log a_{\lfloor Nt\rfloor}}{\sqrt N},
      \frac{T_{\lfloor Nt\rfloor}\log(1+\lambda B)}{\sqrt N}\right)
\ \Longrightarrow\ (F(t),F(t)). \tag{5c}
$$
Each delay is the hypothetical cost of switching at that prefix on a separate copy. The means of the normalized endpoint delays converge as well. At $\theta=0$, $F(1)$ has the law of $\sigma|W(1)|$ by time reversal of increments and reflection. In particular
$$
\mathbb E T_N \sim
\frac{\sigma\sqrt{2/\pi}}{\log(1+\lambda B)}\sqrt N .
$$

To see this, couple all paths on one infinite sequence of independent uniforms, thresholding at $(1+\mu_N)/2$ for positive signs. Almost surely the prefix means in row $N$ converge to $\mu_c$ **jointly** as both the row number $N$ and the prefix length $n$ tend to infinity. This follows by sandwiching between fixed rational thresholds approaching $(1+\mu_c)/2$ and applying the strong law to each. For this argument extend every row indefinitely.

Here are details ensuring uniform control of the nonlinear errors. The sign counts on the geometric blocks above have the same positive lower bound $c_1 n$ for all sufficiently large $n,N$. After a common finite number of such blocks, $A_n\ge 2L$ on all these rows. Indeed each block with both signs has an adjacent change of sign and therefore a bad step. Applying the growth argument from a common starting block gives a common positive linear lower bound on $A_n$ for large $n,N$. The prefix errors in the log multipliers, relative to rates at $\mu_c$, are $o(n)$ jointly. The same holds for their maximum through $n$, by first discarding a bounded number of indices with uniformly bounded increments. Hence $M_n\le K e^{-\alpha n}$ with common random constants on all sufficiently late rows. Formula (5a) then holds with common constants. The running maximum minus $S_n$ is $o(n)$ jointly, so $M_n/P_n$ tends to zero exponentially and $|\log a_n-\log P_n|$ is uniformly bounded. Thus both components on the left of (5c) agree with the interpolated running drawdown of $S$ divided by $\sqrt N$ up to a uniformly vanishing error.

At the critical fixed threshold, Donsker's theorem applies to the independent bounded centered increments with variance $\sigma^2$. Changing the threshold to the one for row $N$ adds mean $b\theta/\sqrt N$ per step and a centered difference whose variance is $O(N^{-1/2})$ per step. Doob's squared maximal inequality within the row makes the maximum of the centered partial differences divided by $\sqrt N$ converge to zero in probability. Taking the running drawdown is Lipschitz in the uniform norm, and interpolation of the grid drawdown changes this operation by at most twice the largest scaled increment. This proves (5c). The path-independent upper estimate on $W_n$ in Section 3.3 and (5b) bound the normalized endpoint delay by a constant times one plus the maximum absolute centered partial sum divided by $\sqrt N$. Its second moment is bounded uniformly by the same maximal inequality. Uniform integrability gives convergence of the means.

**Recurrence on a single path.** For the fixed critical law, (5c) implies $a_n\to0$ in probability, since the limiting scaled negative log has no atom at zero. Nevertheless almost surely
$$
\liminf_n a_n=0,\qquad \limsup_n a_n=1 .
$$
In particular, for any $0<\delta<1/2$, both ranks occur infinitely often even though the expected rank tends to one.

To prove the second assertion about $a_n$, put $R_n=K_0-\log P_n$ for a constant $K_0$ making $R_n\ge 2$ always. Conditional on the past, $\Delta R_n$ is bounded, its second moment is bounded below by a positive constant, and its mean is at most $C e^{-2R_n}$ for a fixed $C$. In fact the two possible log increments are uniformly separated over $q\in[-1,1]$, with fixed positive probabilities. Their mean for $\Delta R$ at $q=0$ is zero. The mean increases with $q$, with bounded derivative, and $q\le P_n^2/4$. Thus for $R_n$ above a sufficiently high level $K_1$,
$$
\mathbb E[\log R_{n+1}-\log R_n\mid\text{past}]\le -c_2/R_n^2
$$
for some $c_2>0$, by Taylor expansion with uniform cubic remainder in $1/R_n$. Starting at any fixed time and stopping upon $R_n\le K_1$ gives a nonnegative supermartingale. It converges almost surely to a finite limit, and summing the stopped drift inequality shows that the sum of $1/R_n^2$ before stopping is finite almost surely. Never stopping would contradict these two conclusions. Doing this from all integer starting times proves infinitely many returns, with $P_n$ bounded below at each return.

At sufficiently late returns, $M_n$ is small and $q_n$ is bounded below by a positive constant. A sufficiently long fixed run of positive signs then brings $q$ above $1-\epsilon$ for any prescribed $\epsilon>0$, since it moves toward one with gain uniformly bounded below there and along that run. Take successive return times separated by at least this run length. The conditional probability of the run at each trial is a fixed positive number, hence there are infinitely many successes almost surely by iterating the conditional failure bound. Use countably many tolerances. The value box, vanishing $d_n$ and the activation formula now give limsup one. Convergence in probability to zero gives liminf zero almost surely by passage to a subsequence. The two mass thresholds with $H=1$ give the rank claims.

## 4. Persistent switching with exponentially accurate control

Here is a different obstruction to assigning a limiting rank. Fix **any positive odd integer** $l$ and set
$$
\gamma=1/8,\quad h=2^{-1/l},\quad a=1+h,\quad b=((99-\sqrt a)/87)^2,\quad \theta=1/10 .
$$
Here $a,b$ denote values, not weights. State A has two actions, both returning to A, with optimal values $a$ and 1. State B has 87 actions, each going to A with probability $\theta$ and B otherwise, all of optimal value $b$. Choose each reward by subtracting $\gamma$ times the expected next optimal maximum from its specified optimal value. These laws can be stored exactly as finite batches. Every deterministic greedy action transition matrix on state-action coordinates is nonnormal. For example any unselected action gives a zero column and a nonzero row.

Use the full ordinary one-hot network of Section 2.1 with $w_i=a_i>0$ initially, so the activation is $\sqrt{q_i}$. At each epoch hold a hard target, update each row $s$ times with its exact expected target $y$ and length $1/2$, then copy. These are gradient steps on individual state-action batches, in any interleaving, so the number of updates per fixed replay store grows linearly in $s$. The exact scalar step is
$$
F(q,y)=q(1+(y-q)/2)^2 .
$$
In a neighborhood of the desired values the gates stay positive for either of the finite epoch lengths $s=l,l+1$. We compare these two lengths **in the same MDP**.

Start sufficiently close to the stated optimum, with the first A value slightly above its limit, the low A value at its limit and all B entries distinct and close to $b$. Use the same initialization for both algorithms. At epoch boundaries all predictions converge geometrically for both. For $s=l$ the greedy action at B changes each epoch and $r(\Phi)$ eventually alternates between 88 and 89 at $\delta=1/100$. For $s=l+1$ the order at B is preserved and the rank is eventually constant.

**Proof.** Write $F_s(q,y)$ for $s$ repetitions at the same $y$. At a positive fixed value $v$, $\partial_q F_s(v,v)=(1-v)^s$ by the chain rule and $\partial_y F_s(v,v)=1-(1-v)^s$ since $F_s(v,v)=v$. Remainders are quadratic near each such point. Let $x$ be the first A error, $z$ the second and $v_i$ the B errors, with $v^+=\max_i v_i$. Write $E$ for their maximum absolute size. With primes denoting the next epoch,
$$
\begin{aligned}
x'&=\lambda x+O(x^2), & \lambda&=\gamma+(1-\gamma)(-h)^s,\\
z'&=\gamma x+O((|z|+|x|)^2),\\
v_i'&=t v_i+(1-t)\gamma(\theta x+(1-\theta)v^+)+O(E^2),
 &t&=(1-b)^s .
\end{aligned} \tag{6}
$$
For the two choices $\lambda=-5/16$ or $\lambda=1/8+7h/16\in[11/32,9/16]$. We have $1.25<b<1.27$, so $-.27<t<.073$ (the lower bound is strict). In particular the B subsystem contracts near zero. More precisely the sup bound using $|t|+(1-t)\gamma$ is below $0.44$ and the other two rows have bounds below $0.57$, leaving room for quadratic errors. Thus there is a common invariant neighborhood with geometric convergence. The sign of the first error alternates for odd $s$ and stays positive for even $s$, since it multiplies by $\lambda+O(x)$ and never hits zero in the small punctured interval. For a common target at B the scalar derivative in the initial value has the strict sign of $t$ throughout a sufficiently small neighborhood. This proves the ordering claims.

To deal with the max kink, note that the B spread contracts by at most $|t|+o(1)$ per epoch by the mean value theorem at fixed target. It is $o(|x|)$ since $|t|<|\lambda|$. For any one representative $v_i$ replace $v^+$ in (6) by $v_i$ with error $o(|x|)$. Its linear coefficient is then $\mu=t+(1-t)\gamma(1-\theta)$, with $|\mu|<0.18<|\lambda|$. To justify division by $x$, the local remainder for this row is $O((|x|+|v_i|+|v^+|)^2)$. Thus $|v_i'|\le(|\mu|+o(1))|v_i|+O(|x|)$, implying $v_i=O(|x|)$ by division and iteration of a strict affine contraction. The same argument gives $z=O(|x|)$. Dividing the recurrences now yields
$$
z/x\to \gamma/\lambda,\qquad
v_i/x\to d_*=\frac{(1-t)\gamma\theta}{\lambda-\mu}.
$$
Indeed the latter ratios iterate an affine contraction plus a vanishing error.

The smallest activation is eventually the low A activation. Its limiting share is exactly $1/100$ by the definition of $b$. Its actual share minus $1/100$ equals
$$
\frac{x}{200}\left(
  \frac{99}{100}\frac{\gamma}{\lambda}
  -\frac{1}{100\sqrt a}
  -\frac{87 d_*}{100\sqrt b}
\right)+o(|x|).
$$
This follows by differentiating the square roots and quotient. For odd $s$, $\gamma/\lambda=-2/5$ and $|d_*|<0.13$ by the bounds above. For even $s$, $\gamma/\lambda\ge2/9$ and $|d_*|<0.10$. Hence the coefficient is strictly negative in the first case and strictly positive in the second. The two smallest shares together exceed $1/100$ in the limit. The threshold rule now proves the assertion. The example deliberately sits at a limiting threshold. At any nonzero matrix limit with all tested gaps nonzero the rank eventually stabilizes by continuity.

### 4.1 More replay can stabilize a suboptimal policy

There is a stronger failure than ambiguity at a limiting rank threshold. The controller can converge at every target copy, have full effective rank, and **choose the wrong action forever**. It can do this for arbitrarily many updates between copies, on exact data with full coverage. In an example below, making just one epoch one visit longer selects the optimal policy permanently. A different example shows that further changes to the replay counts can undo the correction.

The scalar period-two orbit for a *fixed* objective is a known optimization phenomenon. See [Chen and Bruna, Theorems 2 and 3](https://proceedings.mlr.press/v202/chen23b/chen23b.pdf#page=5) and [Ghosh et al., Theorem 1](https://arxiv.org/pdf/2502.20531#page=10) for related matrix dynamics. Our question is what happens when each new target **uses the predictions at the end of the orbit segment**. Even its fixed points now depend on this feedback. This is a different regime from target-frequency results in [tabular Q-learning](https://arxiv.org/pdf/2602.03911).

Consider one decision state. Action 1 pays $R$ and returns to the state. Action 2 pays $c$ and terminates. Use one-hot inputs, two strictly negative off-diagonal weights, no biases, and positive diagonal activations. Initialize each readout equal to its activation. Use hard copies after each epoch. Update **both** rows with the stored exact targets, step $1/2$, in any interleaving. Each row gets $s\ge1$ visits in that epoch. The conclusions also allow the terminating row to have any positive number of visits. All assertions about a policy mean the greedy policy at a copy, evaluated as a stationary policy.

Take
$$
 \gamma=1/3,\qquad R=23/18,\qquad c=47/24 .
$$
Initialize the second prediction at $c$ and write $q$ for the first. The optimum is $(139/72,47/24)$. The greedy policy at any $q>c$ has value $23/12$, losing $1/24$. At the same time the feature matrix has full effective rank at $\delta=0.01$ throughout the experiment for every initialization and schedule specified next.

* For **any varying positive even** replay counts and $3/2\le q_0\le 8/3$, the copied prediction tends to $139/72$ below the initial threshold $9/4$, stays at $9/4$ at equality, and tends to $8/3$ above. At the upper attracting value the visits alternate between $8/3$ and $3/2$, while all copies see $8/3$. Both the correct and the incorrect prediction limits persist on open sets of the original parameters for each fixed even replay count.
* Starting at or above $9/4$, a **single odd epoch**, of any positive length and after any number of positive even epochs, puts the copy policy on the optimal action. With even lengths thereafter every subsequent copy is optimal. Even if further counts are arbitrary, convergence to the optimal predictions is guaranteed here, with possible transient policy changes. Starting below $9/4$, every sequence converges to the optimum.
* Rank can diagnose the within-epoch oscillation at a different tolerance. At the upper attracting orbit the ranks at $\delta=13/28$ alternate between one at high values and two at low values. Indeed the squared ratio of the larger activation to the smaller is $64/47$ on high visits and $47/36$ on low visits, straddling $(15/13)^2$. At the true optimum the ratio squared is $141/139$. These strict inequalities persist locally. With $\delta=0.01$ the full rank throughout follows from the much wider ratio threshold $99^2$.

**General threshold theorem.** Here are a family, a proof of the entire basin statement, and a sharp criterion for when arbitrary later replay preserves convergence. Choose
$$
  2<\alpha<\beta<\sqrt8,\qquad
  \rho=\frac4{\alpha\beta},\quad \gamma=1-\rho,\quad
  R=\rho(\alpha+\beta)-2,\quad v=R/\rho,\quad v<c<2 .
$$
Use $L=4/\beta$, $U=4/\alpha$, $y_0=R+\gamma c$. We have
$$
 L<U<v<y_0<c<2<\alpha<\beta,
$$
since $v-U=(\alpha-2)(1+2/\alpha-\beta/2)>0$ and $2-v=(\alpha-2)(\beta-2)/2$. The policy values are $v$ and $c$, and the optimal action values are $y_0$ and $c$. Use the same balanced initialization with $q_0\in[L,\beta]$ and the second prediction $c$. At copies the full control recurrence is
$$
 y(q)=R+\gamma\max(q,c),\qquad
 f_y(x)=x\left(1+\frac{y-x}{2}\right)^2,\qquad
 q' = f_{y(q)}^{\,s}(q).
$$
Here powers denote iteration. The diagonal and readout parameters both multiply by $1+(y-x)/2$ and all the multipliers used below are positive. The second row does not move.

For all positive even lengths the exact split at $\alpha$ holds with limits $y_0,\alpha,\beta$, respectively. At or above $\alpha$, changing any one length to odd and keeping subsequent lengths even gives permanent optimal copy decisions from that change onward. Over all starts in $[L,\beta]$, **every schedule containing at least one odd epoch** converges to the optimum if and only if
$$
 f_{y_0}(L)<\alpha. \tag{6a}
$$
For the numerical example, $\alpha=9/4$, $\beta=8/3$ and the left side is $30625/13824$. For $\alpha=21/10$, $\beta=8/3$, $c=119/60$, it is $89787/39200>\alpha$. In this second case even **infinitely many** odd epochs can fail. In the whole family the supremum policy loss in the all-even high basin is $6-4\sqrt 2$. This is immediate from $c-v<2-v$ by taking both roots up to $\sqrt8$ and $c$ up to 2.

**Proof.** Write $P(q)=f_{y(q)}(q)$ and $J(q)=f_{y(q)}(P(q))$. Throughout the relevant band of values $[L,\beta]$ and targets $[y_0,y(\beta)]$, $f_y$ is strictly decreasing in its input and increasing in its target. In fact $y(\beta)=\beta+L-2$, so $(2+y)/3\le(\beta+L)/3<L$ since $\beta^2<8$. Also $2+y>\beta$ since $y>L>1$. The derivative in the input is $(1+(y-x)/2)(1+(y-3x)/2)$. The variation in $y$ is positive by the first factor.

If $p=1+(y-q)/2$, the product of the two successive parameter multipliers satisfies
$$
 p\left(1+\frac{y-qp^2}{2}\right)-1
       =(1-p^2)(qp/2-1).
$$
For $q\ge c$ we have $p<1$ and $qp-2=-\rho(q-\alpha)(q-\beta)/2$. For $q<c$ we have $qp-2<0$, because $q+4/q-2\ge2>y_0$. These signs determine $J(q)-q$ once the intermediate value is in the band.

Here are details of the invariant intervals. On $[c,\beta]$ we have $P(q)\ge L$. Indeed extend the formula $p=1+(R-\rho q)/2$ down to $v$. The derivative of $q p^2$ is $p(p-\rho q)$, whose sign can change only from positive to negative. Its minimum is at an endpoint, with endpoint values $v$ and $L$. On $[\alpha,\beta]$ this function decreases from $U$ to $L$ since already $p(\alpha)=2/\alpha<\rho\alpha$.

1. If $L\le q<y_0$, then $y=y_0$ and $y_0<P(q)\le f_{y(\beta)}(L)=\beta$. The product identity gives $q<J(q)<y_0$. The map $f_y$ sends $[q,P(q)]$ into itself, with even iterates increasing toward the middle and odd iterates decreasing. In particular all positive even iterates lie in $[J(q),y_0]$ and odd ones in $[y_0,P(q)]$.
2. If $y_0<q<\alpha$, then $q>y(q)$, $L\le P(q)<y(q)$ and $y(q)<J(q)<q$. For $q<c$, use $P(q)>P(c)$ for the lower bound. The interval $[P(q),q]$ is invariant under this fixed target. Positive even iterates lie in $[y(q),J(q)]$ and odd ones in $[P(q),y(q)]$.
3. If $\alpha\le q\le\beta$, choose $h\in[q,\beta]$ with $h+4/h-2=y(q)$. This is possible by the sign of $qp-2$ and strict increase of $x+4/x-2$ for $x>2$. The fixed-target map exchanges $h$ and $4/h$. It maps $[q,h]$ into $[4/h,P(q)]$ and the latter into $[J(q),h]$, where $J(q)\ge q$, strictly away from the two roots. Hence positive even iterates lie in $[J(q),\beta]$ and odd ones in $[L,U]$.

At $y_0$ nothing changes. This proves invariance even **within** epochs. For all-even schedules the copy sequence is monotone toward the asserted limit. Its distance moved at each epoch is at least $|J(q)-q|$, a continuous function vanishing only at the three candidate limits. If the copy is in $[L,U]$ after the first odd epoch, subsequent positive even lengths keep it below $c$. The claim about a single change follows.

For arbitrary counts below $\alpha$, the distance to $y_0$ strictly decreases at every epoch unless already zero. For $q\le c$, expand
$$
 f_{y_0}(q)-y_0=(q-y_0)\left(1-q+\frac{q(q-y_0)}4\right).
$$
The parenthesis has absolute value below one. It is negative since the map is decreasing (at equality $q=y_0$ use $1-y_0$). Its magnitude is at most $y_0-1$ for $q\le y_0$ and at most $q-1$ for $q\ge y_0$. For $c\le q<\alpha$ we already have $P(q)<q$, and $P(q)+q>2y_0$ follows by starting at $c$ and using $P'(q)\ge-(\rho q)^2/4>-1$, as $\rho\beta=4/\alpha<2$. Thus the first iterate is closer in every case. The bounds in 1 and 2 show that all positive iterates have distance at most
$$
 \max\{|P(q)-y_0|,|J(q)-y_0|\}<|q-y_0|
$$
for $q\ne y_0$ in this lower region. Under (6a) an initial copy $q<\alpha$ stays at or below $\max(q,f_{y_0}(L),y_0)<\alpha$ for all further counts. By compactness the distance tends to zero. A first odd epoch from the higher region enters the lower one. Conversely, if (6a) fails, from $\beta$ use lengths 1, 1 and then only even lengths. The first two copies give $L$ then $f_{y_0}(L)\ge\alpha$, with a suboptimal limit. For strict failure, continuity gives a neighborhood of $\beta$ in which those two steps return strictly above $\alpha$. Repeatedly use sufficiently many even epochs to return to this neighborhood, then two single visits. This proves the infinite counterexample.

**Randomizing the count.** For every member of this family, suppose the conditional probabilities of the two parities given the past are both at least $\pi>0$ at each epoch. The copy predictions converge almost surely to the optimum for every balanced start above, including when (6a) fails. The number of epochs until entering a fixed sufficiently small invariant neighborhood of the optimum has a geometric tail bound, with constants depending on the problem and $\pi$. There is no bounded-length assumption.

Indeed there is a closed interval centered at $y_0$ inside $(L,c)$ on which the fixed-target map is a contraction, because $|1-y_0|<1$. An even-only block enters its interior in uniformly bounded time on each interval $[L,\alpha-\epsilon]$ containing $y_0$, by the continuous lower bound on distance moved and monotonicity. Choose $\epsilon>0$ so small that $\max(c,y(\alpha))<\alpha-\epsilon$. An odd epoch from $[\alpha-\epsilon,\beta]$ lands in $[L,\alpha-\epsilon]$, by 3 above the threshold and 2 below it. If $K$ even epochs suffice on this lower interval, from any copy there is a conditional chance at least $\pi^{K+1}$ of entering the invariant interval in the next $K+1$ epochs. Iterate the conditional failure estimate.

For independent parities with odd probability $p\downarrow0$ and a start in $[\alpha,\beta]$, write $T$ for the number of epochs to the invariant interval, $D$ for the sum of the stationary policy losses over copies, including the initial copy. Then
$$
 pT\ \Longrightarrow\ {\rm Exp}(1),\qquad
 \mathbb E T=1/p+O(1),\qquad
 \mathbb E D=(c-v)(1/p+O(1)).
$$
The time to the first odd epoch is geometric of mean $1/p$, and all preceding copies lose $c-v$. The conditional block success estimate can now use $p(1-p)^K$, giving a uniform $O(1/p)$ upper bound on expected time from anywhere. After the first odd epoch $K$ consecutive evens suffice. Their failure probability is at most $Kp$, so the expected **additional** time is at most $K+Kp\,O(1/p)=O(1)$. This gives all three conclusions. The loss here measures successive greedy policies, not the return on one continuous trajectory.

**Local stability in parameter space.** For fixed even length $2m$ at the repeating row, both roots are fixed at copies. For $q=\alpha,\beta$ the fixed-target derivative of two steps in the initial prediction is
$$
 C(q)=(4/q^2-2)(q^2/4-2)=1-\tfrac12(q-4/q)^2\in(0,1).
$$
Differentiate $f_{x+4/x-2}^{\,2m}(x)=x$ for $x>2$ to get the derivative in the target, then include the target dependence on $q$. The copy derivative is
$$
 C(q)^m+\frac{\gamma(1-C(q)^m)}{1-4/q^2}.
$$
It exceeds one at $\alpha$ and is strictly between zero and one at $\beta$ by $\rho=4/(\alpha\beta)$. In the rational example with $(\alpha,\beta)=(9/4,8/3)$ at length two, the two derivatives are $1381/1296$ and $181/216$.

These derivatives establish attraction of the wrong solution beyond the balanced line. In a positive diagonal row use coordinates $(q,d)=(aw,a^2-w^2)$ near the orbit. They are smooth coordinates since the absolute Jacobian determinant is $2(a^2+w^2)>0$. The update is smooth in $(q,d)$ using (3) and $a^2+w^2=\sqrt{d^2+4q^2}$. Along $d=0$ the off-diagonal Jacobian terms vanish by evenness of the prediction in $d$ and invariance of $d=0$. At $\beta$ the imbalance multiplier of two steps is
$$
 (1-(L-2)^2/4)(1-(\beta-2)^2/4)\in(0,1),
$$
since the two raw residuals are $L-2$ and $\beta-2$. Thus the two-dimensional copy map is a strict contraction in a small neighborhood of $(\beta,0)$ for each fixed positive even count. There the first action is strictly greedy at copies and its target is independent of the other row. All finitely many steps remain on the active diagonal gates by continuity.

For the terminating row, every sufficiently small imbalance at prediction $c$ stays fixed. The prediction error contracts uniformly nearby by the one-step derivative $1-\sqrt{d^2+4c^2}/2$ at that value, which has modulus below one for small $|d|$. The absolute imbalance cannot grow there by (3). Thus the incorrect copy limit persists for an open set of parameters with strictly negative off-diagonal preactivations. For the correct limit the same argument applies on the terminating row. On the repeating row, the target differs from $y_0$ by $\gamma$ times the terminating-row prediction error at the copy. The one-step derivative at $y_0$ again gives a uniform contraction for fitting the current target. Over a fixed epoch the error to $y_0$ thus contracts up to a constant times the geometrically decreasing second-row error. Choosing a sufficiently small initial neighborhood keeps the same greedy branch and proves convergence. No attraction to a particular choice of the neutral scaling on a fitted row is needed.

In particular, with the first rational example one extra visit can switch between these basins even with small parameter perturbations. At the wrong balanced limit, a single odd epoch followed by fixed even counts converges to the correct solution as proved above. The trajectory enters the open correct basin in finite time. Continuity of this finite composition, including the maximum at a possible tie, and strict positivity of its active gates give the claim for all sufficiently close initial parameters at that switch. For a prescribed odd count one can allow any number of preceding epochs of the fixed even length by local stability.

## 5. A sharp normalization for all finite Bellman control problems

Return to (3) with one pair of weights per state-action input. Let $n$ be the number of pairs, rewards bounded in absolute value by $(1-\gamma)V$, $V>0$, and online predictions initially in $[-V,V]$. For a common $D>0$ represent every value as
$$
(a,w)=(A_D(q),q/A_D(q)).
$$
Initialize the target by copying. After an ordinary simultaneous SGD step on a row, **keep the new prediction** and restore this representation on that row. This is a positive rescaling since its activation was positive. In a parameter average, average the actual target weights after the online restoration, with no normalization of the average.

### 5.1 Feasibility and optimality of the scale

Let $G=\sqrt{D^2+4V^2}$. Take $0<\eta\le1/(2G)$. With $|q|,|y|\le V$ the gates stay positive by $|u|\le1/2$ and
$$
q'=q+\alpha(y-q),\qquad
\alpha=\eta(\sqrt{D^2+4q^2}+\eta q(y-q)),\qquad
\tfrac34\eta D\le\alpha\le5/8 . \tag{7}
$$
Indeed $|\eta q(y-q)|\le\eta V\sqrt{D^2+4q^2}$ and $\eta V\le1/4$. Thus the restoration is feasible.

Parameter averages in this model also preserve the value box. Write $a=\sqrt D\cosh z,\ w=\sqrt D\sinh z$, so $q=(D/2)\sinh(2z)$. For a target made of weights $\lambda_j$ on past online pairs, with nonnegative weights summing to one, its prediction is
$$
\bar q=\sum_{j,k}\lambda_j\lambda_k\,\frac D2\sinh(z_j+z_k). \tag{8}
$$
This follows by symmetrizing the product of the two parameter averages. Every term is between $q_j$ and $q_k$. Hence all exact or single-transition targets lie in the box by induction. Hard copies are included. The same property holds for a continuous exponential average by the corresponding double integral.

For $1<r_0\le\lceil pn\rceil$ and $0<\delta<1$ let $k=r_0-1$ and
$$
R=\frac{p(n-k)}{\delta k}>1.
$$
**The sharp threshold for a uniform online rank guarantee** $r\ge r_0$ in this common-imbalance family is
$$
D>\frac{V}{R\sqrt{R^2-1}}. \tag{9}
$$
To prove it, every activation is between $\sqrt D$ and $A_D(V)$. The largest possible fraction of the nuclear mass on the first $k$ entries is
$$
\frac{k A_D(V)}{k A_D(V)+(n-k)\sqrt D}.
$$
It must be **strictly** less than $p$, equivalently $A_D(V)<R\sqrt D$. Since $A_D(V)^4-D A_D(V)^2=V^2$, this is (9). Failure including equality is witnessed by $k$ values $V$ and $n-k$ zeros. They may be optimal values at initialization, with two disjoint states whose actions return to their own state, paying $(1-\gamma)V$ or zero respectively. Hence the infimum is sharp and need not be attained. Target activations in parameter averages obey the same interval bound. For $\delta=0$ all $D>0$ give full rank. For $r_0=1$ no positive threshold is required within this family.

### 5.2 A finite-time bound with moving parameter targets

At epoch $t$ fit the fixed vector $T\bar q_t$ using any order of individual updates (7). Require total step length at least $s_0>0$ per coordinate per epoch. Let the next target parameters mix the epoch endpoint with the old target at rate $\tau_t\ge\tau_0>0$, $\tau_t\le1$. Let $E_0=\|q_0-Q^*\|_\infty$, $h=1-\exp(-3Ds_0/4)$ and $u=1-\tau_0$. Choose $u<\rho<1$ with
$$
1-h+h\gamma\left(1+\frac{2(1-\rho)u}{\rho-u}\right)\le\rho . \tag{10}
$$
Such choices exist by continuity at one. Then the online endpoint after $t$ epochs satisfies $\|q_t-Q^*\|_\infty\le E_0\rho^t$. There is no upper bound on the number of replays. The flow proof is identical with integrated exposure, since its exponential attenuation at fixed target is at most $e^{-Ds_0}$.

Indeed suppose the prediction bound holds through $t$. Sample two indices independently from the parameter weights in (8), conditionally on their realized values. The probability that the older index has age at least $j\ge1$ is at most $2u^j$, by the copy recursion. The error of each term in (8) is bounded by $E_0\rho^t\rho^{-\mathrm{age}}$ using that older age. Thus the target error is bounded by $E_0\rho^t$ times the parenthesis in (10), by summation of geometric tails. The fitted endpoint keeps at most $1-h$ of the old prediction in its convex average with the Bellman target, by (7). The target error after applying $T$ is at most $\gamma$ times the previous bound for the target network. Since (10) makes this multiplier relative to $E_0\rho^t$ strictly less than one, the endpoint error is at most $E_0\rho^{t+1}$. This proves the induction and bounds intermediate errors by the preceding envelope.

### 5.3 Actual random transition samples

There is also almost sure convergence with individual samples and arbitrary interleaving, allowing a target update after any step. Assume every row is selected infinitely often and each fixed initial segment of the parameter history has weight tending to zero in the target (for example infinitely many hard copies). On the $j$th visit to a row use $\eta_j=\eta_0 j^{-\alpha}$ with $0<\alpha\le1$, $0<\eta_0\le1/(2G)$. Require a bounded target $Y_j\in[-V,V]$ whose conditional expectation given the pre-sample information, including the selected row, is $(T\bar q)_i+o(1)$ almost surely. These are row-wise conditions. They allow dependent policies and growing replay with consistent rowwise reward and transition frequencies and conditionally uniform sampling within the row. A permanently biased buffer in general identifies a different fixed point.

On one row split the update into
$$
q'=(1-\lambda_j)q+\lambda_j (T\bar q)_i
   +\lambda_j b_j+\lambda_j \xi_j+\eta_j^2 q(Y_j-q)^2,\qquad
\lambda_j=\eta_j\sqrt{D^2+4q^2},
$$
where $b_j\to0$ is the conditional bias and $\xi_j$ is centered, bounded by $2V$. The $\lambda_j$ are predictable on the visit clock. Partition visits into consecutive blocks ending when the sum of $\eta_j$ first reaches one, restarting after each block. For a block beginning at $l$, the sum is at most $1+\eta_0$ and its squared-step sum is at most $(1+\eta_0)\eta_l$. Hence the total bias and quadratic error over that block tend to zero in absolute sum. The maximal absolute partial sum of $\lambda_j \xi_j$ from the block start tends to zero almost surely. Indeed the maximal Azuma inequality bounds the probability of exceeding any fixed $s>0$ by
$$
2\exp\left(-\frac{s^2}{8 V^2 G^2 (1+\eta_0)\eta_l}\right).
$$
This is summable even over all possible integer start indices. Apply Borel–Cantelli at rational tolerances. In the unrolled recursion up to any position in the block, each error term acquires a subsequent product of $1-\lambda_j$. The weights are nondecreasing in the error index and in $[0,1]$. Summation by parts therefore bounds the weighted noise by twice the maximal partial sum, even though later coefficients can depend on earlier noise.

Let $X$ be the limsup of the online sup errors. It is finite by (7)–(8). Equation (8) and the vanishing old-history weights imply the target limsup is at most $X$, by first excluding an arbitrary finite prefix. From sufficiently late times all mean Bellman targets before the bias term lie within $\gamma(X+\epsilon)$ of the optimum. Block endpoints keep at most $e^{-D}$ of the starting error. The preceding bounds and convex combination imply the limsup of endpoint errors for each row is at most $\gamma(X+\epsilon)$, by iterating the positive part of the excess over that bound. Intermediate errors obey the same limsup bound. Every row is visited infinitely often, so taking the maximum over finitely many rows and letting $\epsilon\downarrow0$ gives $X\le\gamma X$. This proves convergence while (9) holds at every online step.

The scalar noisy row used in Section 3.2 is a special case of this block argument with conditional target zero, $D=V=1$, and steps at most $1/8$. It does not require any bound on the other row's reward.

## 6. A shared network with no post-step normalization

The previous calibration uses separate channels. The following result permits overlap, moving gates and cross-row interference. In particular, in this regime the **least nonnegative penalty strength is zero**. This guarantee trades against an initialization condition, a step-size rule and coverage. It does not require interpolation after any step.

Use arbitrary inputs with $\|x_i\|\le1$ and $m\ge n$ hidden units. Let $H(U)=[XU]_+$ be the $n$ by $m$ feature matrix with row vectors denoted by $H_i^\top$, and $q=H(U)w$. Train the actual two-layer network, initialized with $w_0=0$, and copy to the target. Let $g=1-\gamma$, $V>0$, $\|Q^*\|_\infty\le V$, and $0<\tau_0\le1$. Fix $\epsilon>0$ with $n\epsilon\le\tau_0 g/512$. Set
$$
\rho=1-\tau_0 g/4,\qquad B_t=V\rho^t,\qquad
\Lambda=\frac{12nV}{\tau_0 g}.
$$
The initial scale $A>0$ must satisfy
$$
\max_{i,j}\left|\frac{H_i(U_0)^\top H_j(U_0)}{A^2}-1_{\{i=j\}}\right|
 \le\epsilon/2,\qquad A^4\ge32\Lambda^2/\epsilon. \tag{11}
$$
For example, with one-hot inputs use $A I$ and any extra columns whose per-row norm is at most $A\sqrt{\epsilon/2}$. Extra channels may be shared across all inputs. Small perturbations inside the strict bounds are allowed. More generally the condition is on the initial activations, with no lower bound on the absolute sizes of preactivations at the individual gates.

In epoch $t$, freeze an arbitrary target vector $y$ with $\|y-T\bar q_t\|_\infty\le g B_t/16$. Take ordinary simultaneous SGD steps on squared error, one row at a time in any order, with length $\alpha/A^2$ for $0<\alpha\le1$ possibly varying. Require cumulative $\alpha$ on **each** row at least $\log(32/g)$ per epoch. Each epoch can otherwise have any finite length. At its end mix the online parameters into the target at $\tau\in[\tau_0,1]$. This includes the usual periodic hard update.

**Shared-network theorem.** At epoch starts both online and target prediction errors in sup norm are at most $B_t$. Throughout training, including parameter averages, all $n$ singular values of the feature matrix lie in
$$
[A\sqrt{1-n\epsilon},\, A\sqrt{1+n\epsilon}]. \tag{12}
$$
Thus to guarantee any feasible $r_0>1$ at $0<\delta<1$, further choose $\sqrt{(1+n\epsilon)/(1-n\epsilon)}<R$ from (9). This is always possible. At $\delta=0$ (12) itself gives full rank. Both trajectories converge in value to $Q^*$, including predictions at intermediate steps. There is no restriction on the sequence of greedy policies. No normality assumption is used.

### 6.1 Proof by a bound on the entire training path

Write $W=2\Lambda/A$. In addition to the two error bounds we maintain
$$
\ell_t=W\|U_t-\bar U_t\|_F\le g B_t/16 .
$$
All conditions hold initially. In any epoch define its expenditure $P$ as the running sum of $\alpha|y_i-q_i|$ over the actual visited rows, just before each update. We show $P\le3n B_t$ for all prefixes. In particular the cumulative expenditure over all epochs is at most $\Lambda=\sum_t 3n B_t$.

For clarity first derive estimates under the cumulative expenditure bound up to a prefix. As long as $\|H_i\|\le2A$ and $\|w\|\le W$, one update with residual $r=y_i-q_i$ has
$$
\Delta w=\frac{\alpha r}{A^2}H_i,\qquad
\Delta U=\frac{\alpha r}{A^2} x_i (B_i\odot w)^\top ,
$$
where $B_i$ is the column vector of gate derivatives at this input. Consequently at all such prefixes
$$
\|w\|\le W,\qquad
\|U-U_0\|_F\le W\Lambda/A^2,\qquad
\|H_i-H_i(U_0)\|\le W\Lambda/A^2\le A\epsilon/16. \tag{13}
$$
The last step uses (11) and the Lipschitz property of ReLU. These estimates propagate the required norm bounds, by induction starting with $\|H_i(U_0)\|\le A\sqrt{1+\epsilon/2}$. In particular every normalized inner product differs from its initial value by at most $\epsilon/4$ by subtracting one factor at a time. The same bounds hold for convex combinations of past parameters by the norm balls in (13). Entrywise distance at most $\epsilon$ from identity for $HH^\top/A^2$ implies (12) by the quadratic form bound $\epsilon\|v\|_1^2\le n\epsilon\|v\|^2$.

Suppose now that the cumulative expenditure bound holds including the proposed step. The prediction change is
$$
q'_j-q_j=\frac{\alpha r}{A^2}H_j^\top H_i+(H'_j-H_j)^\top w' .
$$
Use $\|H'_j-H_j\|\le\|\Delta U\|_F$, the preceding inner product bound, and $W^2/A^2\le\epsilon/8$. The exact response then satisfies
$$
|q'_j-q_j-\alpha r\,1_{\{i=j\}}|\le\epsilon\alpha |r| . \tag{14}
$$
No approximation of the ReLU derivatives between iterates has been made.

To close the induction, at the start of the epoch $\|y-Q^*\|_\infty\le(1-15g/16)B_t$, so $L_0=\|y-q_t\|_1\le2nB_t$. An ideal single-coordinate step would reduce the current $L=\|y-q\|_1$ by $\alpha |r|$. From (14) the actual decrease is at least $(1-n\epsilon)\alpha |r|$. If this has held up to the current iterate, then even **before** bounding the proposed response we have
$$
P+\alpha |r|\le P+L\le L_0+n\epsilon P\le 3nB_t
$$
using $P\le3nB_t$ for the old prefix. Together with the previous epochs this justifies the cumulative bound including the proposed step, hence (13) at the new iterate and (14). Induction proves all the estimates for every finite prefix, uniformly in the replay count.

For each row, the ideal update with fixed target contracts its residual by $1-\alpha$ when visited and leaves it alone otherwise. The accumulated error from (14) in sup norm is at most $\epsilon P$. At the endpoint $q^+$ we obtain
$$
\|q^+-y\|_\infty\le 2 B_t\,g/32 + 3n\epsilon B_t\le gB_t/8,
\qquad \|q^+-Q^*\|_\infty\le(1-3g/4)B_t .
$$
At intermediate steps the same argument with the exponential attenuation replaced by one gives an $O(B_t)$ bound.

The movement of $U$ over the epoch, multiplied by $W$, is at most
$$
(W^2/A^2)P\le 3\tau_0 g B_t/4096 .
$$
Thus the lag after the target update satisfies
$$
\ell_{t+1}\le(1-\tau)(\ell_t+3\tau_0 g B_t/4096)\le g B_{t+1}/16.
$$
For the prediction of the new target, compare it with $(1-\tau)\bar q_t+\tau q^+$. Subtract the old and new feature matrices separately in the two readout terms. Lipschitz continuity of the features and the bound on both readout norms give discrepancy at most
$$
2\tau(1-\tau)W\|U^+-\bar U_t\|_F
 \le 2\tau(1-\tau)(\ell_t+3\tau_0 g B_t/4096).
$$
Adding this to $(1-3\tau g/4)B_t$ yields at most $B_{t+1}$. This closes the induction for arbitrarily many epochs.

**Actual gate changes are possible.** With two one-hot rows, use two dedicated columns $A I$ and a shared extra column with positive entries $(s,x)$, $s=A\sqrt{\epsilon}/4$ and $0<x<s$. Use $\gamma=0$, $V=1$, labels $(1,-1)$ and unit $\alpha$ on rows one and two, in that order. The first step leaves the hidden layer fixed and creates readout $s/A^2$ on the shared column. On the second step that entry's preactivation on row two changes by $-(1+xs/A^2)s/A^4$. Taking $x<s/A^4$ kills this gate. Additional visits meet the coverage condition. A small positive discount with a zero first target network and the same rewards gives the same first two steps (increase $V$ if needed). Thus even within the guarantee the activation pattern need not be fixed.

### 6.2 Flow and statistical versions

In the same setting take continuous semi-gradient training for finite epochs, with nonnegative piecewise constant row rates $\alpha_i(s)/A^2$, finitely many changes per epoch, and integrated $\alpha_i$ at least $\log(32/g)$ on each row. Copy or mix targets at boundaries as before. The result holds for every path using allowed ReLU gate derivatives, with the same constants.

Indeed set $\dot P=\sum_i\alpha_i|y_i-q_i|$. Under the same bounds,
$$
\|\dot w\|\le 2\dot P/A,\quad
\|\dot U\|_F\le W\dot P/A^2,\quad
|\dot q_j-\alpha_j(y_j-q_j)|\le\epsilon\dot P .
$$
These follow by summing the differential responses and using the same normalized Gram bound. Thus $\dot L\le-(1-n\epsilon)\dot P$ almost everywhere, including at zero residuals by absolute continuity. Integration keeps $P\le 2nB_t/(1-n\epsilon)<3n B_t$. For a formal continuation argument, stop at the first failure of $\|H_i\|<2A$, $\|w\|<W$ or $P<3nB_t$ in an epoch. Integration through the stopping point gives strict bounds, since even the total allowance over finitely many epochs is strictly less than $\Lambda$. Variation of constants for each scalar residual now proves the same endpoint estimates and the lag proof is unchanged.

For existence with set-valued derivatives at zero, on each constant-rate interval the admissible velocities form a locally bounded compact convex set at every parameter, with closed graph. This follows from the compact intervals of gate multipliers, the continuous forward pass and the affine dependence of the velocity on those multipliers. Locally take Euler polygons with mesh tending to zero, on a common short interval kept in a compact ball by the speed bound. A uniformly convergent subsequence exists by equicontinuity. At any time, velocities at sufficiently close arguments lie in the velocity set at that point of the limit path plus any prescribed small closed ball, by compactness and the closed graph. Hence short-interval difference quotients of the limit lie in the same enlarged convex set, by averaging the polygon velocities. Taking derivatives almost everywhere and shrinking the enlargement proves the inclusion. The bounds above allow continuation through every finite epoch. This argument does not require all solutions to agree.

For a sampling version of the shared result assume $|R|\le gV$. At each epoch, conditionally on the current networks, make a single target table by averaging $N_t$ independent bounded transition samples per row, with the true conditional law. Each sampled target has absolute value at most $2V$ as long as the induction has held. With
$$
N_t\ge 2048\,V^2(g B_t)^{-2}\log(4n(t+1)^2/\xi),\qquad 0<\xi<1 ,
$$
Hoeffding's inequality gives row failure probability at most $\xi/(2n(t+1)^2)$ for the prescribed error. Union bound the first failure over rows and epochs. Thus the joint guarantee holds with probability at least $1-\xi$, including convergence with indefinitely growing batches. Once targets are stored the order of training can depend on the table. Independent row access is sufficient. The analysis of ordinary replay of individual noisy targets in Section 5.3 concerns the separate normalized model.

### 6.3 Why a scale requirement appears

With $n,\delta,r_0,\tau_0,\gamma$ fixed, $0<\delta<1$ and $1<r_0\le\lceil pn\rceil$, (11) suffices with $A=O(\sqrt V)$ for initial designs satisfying its relative Gram condition. A uniform guarantee over these designs, training schedules and MDPs requires $A=\Omega(\sqrt V)$.

Use the initial feature matrix $A I$ on one-hot inputs with strictly negative off-diagonal preactivations and $w=0$. Use the two-state example attaining the extreme profile in Section 5.1, with $k$ high and $n-k$ low values. Choose hard copies and a sufficiently small constant length
$$
0<\eta\le\min(1/A^2,\,1/(2\sqrt{A^4+4V^2})).
$$
Use the same fixed number of updates on every row per epoch, sufficient for coverage. No restoration is used. The low rows stay fixed. The high rows are identical at copies, with epoch target $(1-\gamma)V+\gamma q_t$. They remain in $[0,V]$, with $0<d\le A^2$ by (3) and the same convex-average bounds as in (7) using the current imbalance. They are nondecreasing. After the first update the gains of the convex averages are bounded below by a positive constant because $a^2+w^2\ge 2q$ and the predictions are already positive. Hence they converge to $V$ by contraction at copies. Each such activation is at least $\sqrt q$ since $a>|w|$. If $A<\sqrt V/R$, eventually the top $k$ entries have mass fraction strictly greater than $p$, violating the required rank even as the values converge. This proves the scale order, with no claim of sharp dependence on the other parameters.

## 7. Boundaries of the results

The shared theorem uses a nearly orthogonal initial row design and stored targets, with exposure conditions. Its estimates permit fully shared columns and changing gates. It complements [Xu and Gu](https://arxiv.org/pdf/1912.04511) on overparameterized neural Q-learning, [Gaur et al.](https://proceedings.mlr.press/v202/gaur23a/gaur23a.pdf) on fitted Q-iteration via a convex subproblem, and [Wille et al.](https://arxiv.org/pdf/2612.27450v1) on tabular target schedules. The simple scalar subsystem gives sharper thresholds for a more restrictive network and permits single-transition SGD. These are different guarantees. The rank formula uses the measured singular values throughout. The examples show why an assertion of universal collapse, or a requirement that convergence alone force or prevent it, would be too strong.
