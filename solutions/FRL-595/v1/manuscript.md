# Streaming emphatic TD by waiting for state returns

**FRL-595, 26 December 2026.** With the finite conditional reward variance of [Yu (2015), p. 3](https://proceedings.mlr.press/v40/Yu15.pdf#page=3), the answer to the fully observed streaming question is **yes**. This includes deterministic rewards on a finite transition set. If arbitrary stochastic reward kernels with only finite means are allowed, the answer is **no**. Section 8 gives a single-law obstruction even if all absolute moments below order two are finite.

The distinction matters because the catalogue lists the state and successor separately from their features but does not specify a reward tail class. We use state labels only for equality. The result does not address a learner restricted to the feature stream when different states can share their features. All rate constants are pointwise in the instance. Priority is unestablished.

## 1. Result

Write $d_\mu$ for the stationary law of the irreducible behavior chain, $P$ for the target transition matrix and $r$ for target mean rewards. All probability vectors in matrix products are rows. Assume target actions are covered by behavior actions, as is usual in the bounded-ratio assumption. Rewards are real functions on the finite transition set, or fresh conditional draws with finite second moments given $(s,a,s')$, as in Yu (2015, p. 3). The behavior policy is stationary. Write $V=(I-\gamma P)^{-1}r$.

**Theorem.** On every such finite MDP, for every full-rank feature matrix $\Phi$ with row norms at most one, there is a single universal streaming algorithm, using $O(d)$ words and $O(d)$ operations per incoming transition, with reported parameters converging almost surely to the unique solution
$$
\Phi^\top W(I-\gamma P)\Phi\theta^\star=\Phi^\top W r,
\qquad w=(1-\gamma)d_\mu (I-\gamma P)^{-1},\quad W=\operatorname{diag}(w).
$$
For all $t\ge1$, counting every observed behavior transition including discarded ones,
$$
\|\Phi\theta^\star-V\|_w \le (1-\gamma)^{-1/2}\inf_\theta\|\Phi\theta-V\|_w,\qquad
\mathbb E\|\theta_t-\theta^\star\|_2^2 \le C/t.
$$
The unscaled TD direction (zero on idle steps) has uniformly bounded second moment, both indexed by completed updates and indexed by raw time. The returned prediction has mean-square error at most $C/t$ relative to its limit since $\|\Phi x\|_w\le\|x\|_2$. The rate constant is instance dependent and may depend on conditioning of $\Phi$. Neither the approximation factor nor the weight depends on the features. There is no assumption of a known mixing rate, stationary law, state count, transition kernel, reward bound, feature covariance or numerical upper bound on importance ratios.

The weighting and projected fixed point are the ETD(0) ones up to normalization. [Sutton, Mahmood and White, Eqs. (26)–(27)](https://arxiv.org/pdf/1503.04269v2) derive this occupancy weighting. [Hallak, Tamar and Mannor, Theorem 1](https://arxiv.org/pdf/1508.03411#page=3) establish the weighted Jensen contraction used below, with a tighter instance-dependent coefficient. The contribution considered here is the streaming realization and rate without transition knowledge, a supplied envelope or a backward product of ratios.

We simulate the state at a geometric time under the target policy. Weighting the reservoir sample by its excursion length gives the behavior-stationary start law in the expected TD direction. At each accepted transition only the current ratio enters. Finite expected waiting replaces the product of ratios in a follow-on trace. The learner uses a genuine one-step bootstrapped TD residual and never sums simulated rewards.

## 2. State machine

For now let $B\ge1$ bound every ratio on behavior support. Use a fixed reference state $o$, the current state at initialization. Start at a decision epoch with state $o$. All random coins below are fresh and independent. Ending a block at $o$ leaves the **next** transition unused.

1. Observe one complete behavior excursion from $o$ to its first positive return. Let $L$ count transitions. Reservoir-sample one **origin** state $Y$ from them. On transition $i$, replace $Y$ by the current state with probability $1/i$. Do not include the returned endpoint a second time.
2. Set the requested state to $Y$. Discard transitions whose origin is different. At a visit to the requested state, accept the transition with probability $\rho(s,a)/B$. On rejection keep the request and wait for another visit. On acceptance toss a coin. With probability $\gamma$ change the request to the successor and continue. Otherwise retain only the current pair of features and reward, and finish sampling. There is a fresh acceptance test even at the first requested state.
3. With the pre-update vector $x$, form
$$
g=L\phi(s)\big[R+\gamma\phi(s')^\top x-\phi(s)^\top x\big].
$$
Keep this vector until the behavior chain reaches $o$, immediately if the retained successor is $o$. At the block end execute update $j$ with $\alpha_j=j^{-3/4}$,
$$
x_j=x_{j-1}+\alpha_j g_j,\qquad x_0=0,\qquad
m_j=m_{j-1}+(x_{j-1}-m_{j-1})/j,\quad m_0=0 .
$$
Compute the average before overwriting the old $x$. When $j$ is a power of two, set the reported parameter to $m_j$. Hold it until the next such update. Initially report zero. Start a new block.

The phase, one state request (also the reservoir), reference label, counters, next reporting index and scalar parameters take constant additional words in the usual streaming arithmetic model. Drawing a coin, comparing state labels and taking fixed powers cost constant time. Neither the geometric number of steps nor a return time is processed in an inner loop on a single input. Each raw transition advances one phase and can complete at most one update. The two feature vectors arrive with the input. No action list is scanned.

## 3. The exact sampling law

After $i$ reservoir observations each past position has probability $1/i$, by induction. Conditional on the excursion, $L f(Y)$ therefore has conditional mean $\sum_{i=0}^{L-1} f(S_i)$. The vector $u(s)$ of expected visit counts over these origins is finite. Indeed finite irreducibility gives constants $h<\infty$ and $p>0$ for hitting each requested state within $h$ steps from anywhere, including a positive return when starting there. Repeated blocks of $h$ give a geometric tail. For each state, shifting the sum of visits by one step changes it only by the two identical endpoints. Thus $uP_\mu=u$, by conditioning on each transition before the return. Uniqueness gives $u=\ell d_\mu$ with $\ell=\mathbb E_o L=1/d_\mu(o)$, since $u(o)=1$.

At a visit to $s$, the probability of acceptance with action $a$, reward and successor in a measurable set $D$ is
$$
\mu(a|s)\frac{\rho(s,a)}{B}\,K(D|s,a)=B^{-1}\pi(a|s)K(D|s,a).
$$
Here $K$ is the joint reward/transition kernel. The acceptance probability is $1/B$. On a failure the next visit is a stopping time, with a fresh transition kernel. Summing over failures gives the exact target transition. In particular, the elapsed time is allowed to depend on the accepted sample. No independence between those quantities is used. The strong Markov property at successive fresh origins and the independent stopping coins give precisely $k$ accepted continuation transitions before the retained one with probability $(1-\gamma)\gamma^k$. Thus the retained origin has conditional law $Q(Y,\cdot)$ given the first excursion and reservoir, where $Q=(1-\gamma)\sum_{k\ge0}\gamma^k P^k$. Its final outgoing transition has the target law. For every integrable sample function $f$ this proves
$$
\mathbb E[L f(s,a,R,s')]=\ell\sum_s w_s\,\mathbb E_\pi[f\mid s],\qquad w=d_\mu Q.
$$
The calculation uses the factor $L$. A uniformly selected position in a uniformly selected excursion alone can bias the law. For example, the unweighted root probability is $\mathbb E[1/L]$, strictly larger than $1/\mathbb E L$ when the return time is nonconstant.

Complete blocks, including durations $D_j$, are iid conditional on the reference $o$ by the strong Markov property at the block boundaries. Durations have an exponential moment. From any sampling state there is probability at least $p(1-\gamma)/B$ to hit the requested origin and accept and stop there within $h+1$ steps. Iterating this uniform lower bound gives a geometric tail even as requests change. The initial excursion and the final return also have geometric tails on a bounded mesh. A union bound on their sum suffices. Thus the unscaled sample matrix $A_j=L_j\phi(s)(\phi(s)-\gamma\phi(s'))^\top$ and right side $b_j=L_j\phi(s)R$ have finite second moments. The matrix is notation for analysis only.

## 4. Approximation and coercivity

The weight is a strictly positive probability law and $w-\gamma wP=(1-\gamma)d_\mu$. Jensen's inequality gives
$$
\|\gamma Pf\|_w^2\le \gamma^2\sum_s(wP)_s f(s)^2
=\gamma\big(\|f\|_w^2-(1-\gamma)\|f\|_{d_\mu}^2\big)\le\gamma\|f\|_w^2 .
$$
Thus for $A=\mathbb E A_j=\ell\Phi^\top W(I-\gamma P)\Phi$, $b=\mathbb E b_j=\ell\Phi^\top Wr$, we have $v^\top Av\ge\ell(1-\sqrt\gamma)\|\Phi v\|_w^2\ge a\|v\|^2$ with $a>0$ by full column rank. In particular $A$ is invertible, and the unknown scalar $\ell$ cancels from the solution. Write $\Pi$ for orthogonal projection onto the feature span under $w$. Then $v^\star=\Phi\theta^\star=\Pi(r+\gamma Pv^\star)$, so
$$
\|V-v^\star\|_w^2=\|V-\Pi V\|_w^2+\|\Pi\gamma P(V-v^\star)\|_w^2
\le\|V-\Pi V\|_w^2+\gamma\|V-v^\star\|_w^2.
$$

## 5. A finite-sample averaging argument

All constants in this section may depend on the instance and $o$. With $e_j=x_j-\theta^\star$ write
$$
e_j=(I-\alpha_j A)e_{j-1}+\alpha_j \xi_j,\qquad
\xi_j=b_j-b-(A_j-A)x_{j-1}.
$$
Relative to the filtration at block ends, $\xi_j$ is a martingale difference with conditional second moment at most $c(1+\|e_{j-1}\|^2)$. For some finite $c$,
$$
\mathbb E[\|e_j\|^2\mid\mathcal F_{j-1}]
\le (1-2a\alpha_j+c\alpha_j^2)\|e_{j-1}\|^2+c\alpha_j^2 .
$$
Enlarge $j_0$ so that the coefficient is nonnegative and at most $1-a\alpha_j$ and $a\alpha_j<1$ thereafter. It follows that $\mathbb E\|e_j\|^2=O(\alpha_j)$. Indeed $\alpha_{j-1}-\alpha_j=o(\alpha_j^2)$, so substituting $K\alpha_{j-1}$ for the previous moment bounds the next by $K\alpha_j$ for large $j$ and $K\ge2c/a$. Increase $K$ for the finite initial segment.

Consequently $M_n=\sum_{j=1}^n \alpha_j\xi_j$ has bounded second moments by orthogonality and summability of $\alpha_j^2$. It converges almost surely, and $\mathbb E\sup_n\|M_n\|^2<\infty$ by the $L^2$ martingale maximal inequality. For clarity, this also controls the supremum of the raw iterates. For large $j$ one has $\|I-\alpha_j A\|_{\rm op}\le 1-a\alpha_j/2$ by squaring. Put $F_{n,j}=\prod_{i=j+1}^n(I-\alpha_i A)$, $F_{n,n}=I$. For $n>m\ge j_0$ the variation-of-constants identity gives
$$
e_n=F_{n,m}e_m+(M_n-M_m)-\sum_{j=m+1}^{n-1} F_{n,j+1}\alpha_{j+1}A(M_j-M_m).
$$
The sum of the coefficient norms is at most $2\|A\|_{\rm op}/a$, by telescoping the products of $1-a\alpha_i/2$. For fixed $m$, $F_{n,m}\to0$ since $\sum\alpha_j=\infty$. First fix $m=j_0$ to bound $\mathbb E\sup_n\|x_n\|^2$, then let $m$ tend to infinity in the limsup bound to get $e_n\to0$ almost surely.

The formal proof also gives a shorter stability estimate. If $M_i\to L_0$ along a sample path and $c=a/2$, set $z_i=e_i-(M_i-L_0)$. For $i\ge m$ in the contracting regime and $\sup_{i\ge m}\|M_i-L_0\|\le r_0$,
$$
\|z_{i+1}\|\le (1-c\alpha_{i+1})\|z_i\|+\alpha_{i+1}\|A\|_{\rm op}r_0.
$$
Iteration bounds $\|z_n\|$ by the product of contraction factors times $\|z_m\|$, plus $\|A\|_{\rm op}r_0/c$. This gives the same pathwise limit and supremum control. The certificate uses a zero-based step index after discarding a finite initial segment.

For $m_n=n^{-1}\sum_{j=1}^n x_{j-1}$ the exact identity is
$$
nA(m_n-\theta^\star)=\sum_{j=1}^n\xi_j+e_0/\alpha_1-e_n/\alpha_n+
\sum_{j=1}^{n-1} (\alpha_{j+1}^{-1}-\alpha_j^{-1})e_j .
$$
The first sum has $L^2$ norm $O(\sqrt n)$ by martingale orthogonality. The endpoint and the last sum have $L^2$ norms $O(n^{3/8})$ by the bound on $e_j$ and $\sum_{j<n} j^{-1/4}j^{-3/8}=O(n^{3/8})$. Hence $\mathbb E\|m_n-\theta^\star\|^2\le C/n$ with no spectral parameter in the algorithm.

## 6. Raw time, second moments and an unknown ratio bound

If $B$ is unknown, start at $B=1$. On **every** incoming transition, before any other operation, if $\rho>B$ replace $B$ by $\rho$, erase the partial block, restart both iterates and counters at zero and use the incoming successor as the new reference, discarding the transition. Otherwise follow Section 2. For the proof let $B_\star$ be the true finite maximum over behavior support. If $B_\star=1$ put $\tau=0$. Otherwise let $\tau$ count the transitions through its first occurrence. This is a stopping time, although the algorithm never needs to recognize the last reset. A maximizing pair has positive probability of occurrence in a bounded number of steps from every state, so $\mathbb P(\tau>t)\le c e^{-bt}$. At $\tau$ the algorithm has fresh zero iterates and no more resets. Conditional on $\mathcal F_\tau$ the preceding analysis applies, uniformly over the finitely many possible roots. The same limit holds for every root.

Choose $\lambda>0$ with $M=\max_o\mathbb E_o e^{\lambda D}<\infty$ for $B_\star$. Choose $0<c_0<1/2$ with $c_0\log M<\lambda/4$. Except on an event of probability $O(e^{-b't})$, $\tau\le t/2$ and the number of completed blocks after $\tau$ by time $t$ is at least $\lfloor c_0 t\rfloor$. This follows by conditional exponential Markov inequality for their total duration. Hence the reported power-of-two index is between $c_0t/4$ and $t$ for large $t$. Conditional on the restart history, bound the squared error on this event by the **sum** of the squared errors of all deterministic dyadic snapshots in this interval. Its expectation is at most $\sum_{2^i\ge c_0t/4} C2^{-i}=O(1/t)$. This avoids conditioning a snapshot on its cost.

Here is a direct tail check that needs no fourth reward moment. Condition on the entire state, action and coin skeleton. All stopping decisions depend only on this skeleton. Every retained reward has conditional $L^2$ norm bounded by a fixed $R_2$, by finiteness and the reward assumption. For the completed blocks of any one epoch up to time $t$, the conditional $L^2$ norm of $x_j$ plus $1+R_2$ grows by a factor at most $1+2\alpha_j L_j$ per update, by the triangle inequality. Uniformly over skeletons,
$$
\sum_{j\le n}\log(1+2\alpha_j L_j)
\le 2\sqrt2 \sum_{j\le n}\sqrt{\alpha_j L_j}
\le 2\sqrt{2t\sum_{j\le t}j^{-3/4}}=O(t^{5/8})
$$
since $\sum L_j\le t$. This also bounds the growth of a reported average. A single unscaled direction costs at most an extra factor $O(t)$ in conditional $L^2$. Multiplying the squared bounds by the exponentially small bad-event probability gives $o(1/t)$ for prediction error and a bounded contribution to the raw direction moment. The same reasoning handles pre-final epochs. Almost-sure convergence follows from almost-sure finiteness of $\tau$, infinitely many completed finite blocks and convergence of the arithmetic averages.

For completeness, after the final restart a raw-time direction is zero except at a block end. For any $k\ge1$ set $b_k=\mathbb E_o[L^2(1+R^2)\mathbf1_{D=k}]$ for a fresh block. Its sum is finite. At raw time $t$, sum over possible block start times $s<t$. Conditional on the history at a start, the expected squared direction contributed at $t$ is at most $8(1+\|x\|^2)b_{t-s}$. There is at most one start at $s$, and $\mathbb E\sup_j\|x_j\|^2<\infty$. Summing, uniformly over roots, gives the desired raw-time bound. At a deterministic block index independence immediately gives the same boundedness after restart. In detail, let $g^{\rm raw}_t$ denote the unscaled direction applied at transition $t$, or zero if none is applied. The event $\{\tau>t\}$ is measurable with respect to the state, action and coin skeleton. The conditional growth estimate and the exponential tail give
$$
\mathbb E[\|g^{\rm raw}_t\|^2\mathbf1_{\{\tau>t\}}]\le C t^2\exp(Ct^{5/8}-bt).
$$
This upper bound is summable. Hence the total squared norm of all pre-final updates is integrable. In particular it dominates the pre-final contribution to the second moment at any globally indexed update. Subsequent indices are deterministic shifts conditional on the restart history. The reported parameter changes have bounded second moments as well.

## 7. Scope and prior work

The procedure can be slow when a requested state is rare. Its guarantee is pointwise in the MDP. The rate is in the original clock and does not hide a growing buffer. The implementation waits for a specific state identity, even when another state has matching features. The finite second-moment premise is explicit because a finite state/action alphabet by itself does not bound the tails of arbitrary reward distributions. The term “TD” here refers to the bootstrapped one-step residual, with a private training iterate and a reported average. The algorithm does not prove that an unmodified backward emphatic trace has finite variance.


The published results deserve precise attribution. [Kolter, Example 1](https://proceedings.neurips.cc/paper_files/paper/2011/file/fe2d010308a6b3799a3d9c728ee74244-Paper.pdf#page=3) gives the approximation obstruction for the usual off-policy projection. [Yu, Theorem 2.2 and Remark A.1](https://proceedings.mlr.press/v40/Yu15.pdf) separates convergence of emphatic TD from bounded second moments of the follow-on trace. [Sutton, Mahmood and White, §§5 and 9](https://arxiv.org/pdf/1503.04269v2) discuss access to individual states and leave approximation bounds for further work. The present question is a sharpened combination of desiderata.

[Mandel et al., Algorithm 2](https://grail.cs.washington.edu/wp-content/uploads/2016/09/mandel2016oeo.pdf#page=5) use rejection sampling on stored per-state queues. [Chung et al.](https://marcpickett.com/cl2018/CL-2018_paper_71.pdf) use acceptance of actions for streaming off-policy updates with behavior-origin weighting. Chung and colleagues also suggest tracking the envelope with a running maximum, following [Caffo, Booth and Davison, Algorithm 2 and Theorem 1](https://academic.oup.com/biomet/article-pdf/89/4/745/667137/890745.pdf#page=3). Here a new ratio record restarts the TD recursion, and the raw-clock analysis controls the cost of this transient. Every requested sample comes from a future visit. The weighted reservoir excursion and geometric target rollout produce the emphatic origin law, and we charge every transition used in the process.

[Zhang and Whiteson, Theorem 5](https://www.jmlr.org/papers/volume23/21-0934/21-0934.pdf#page=12) give an $O(\log^3 t/t)$ bound for projected truncated ETD under their conditions. Their Lemma 3 supplies a sufficient condition for negative definiteness. A separate direct calculation shows that a long enough instance-specific truncation can itself be contractive in its own norm. Indeed
$$
w_n=(1-\gamma)d_\mu\sum_{k=0}^n\gamma^kP^k,\qquad
w_n-\gamma w_nP=(1-\gamma)(d_\mu-\gamma^{n+1}d_\mu P^{n+1})
$$
is componentwise positive once $\gamma^{n+1}<\min_s d_\mu(s)$. This sufficient horizon uses an unknown instance parameter. The target here uses the full resolvent.

## 8. The sharp reward-moment boundary

If the reward in FRL-595 means an arbitrary fresh random draw with a finite mean, the unrestricted assertion is false. In fact, **even finiteness of every absolute moment of order below two does not suffice**. This concerns the pointwise rate with a freely instance-dependent constant, already without computational restrictions. A two-point argument at a different instance for each sample size would not establish this claim.

Consider one state, one action, feature $1$, identical policies, and discount $1/2$. Let the rewards be iid with law $P$ and mean $m(P)$. The approximation condition forces exact value $2m(P)$, so dividing the learner's prediction by two gives a mean estimator $Z_t$. If a universal method worked, for every admissible $P$ it would satisfy
$$
\mathbb E_P[(Z_t-m(P))^2]\le C(P)/t
$$
for all sufficiently large $t$. Arbitrary private randomization is allowed.

Start with $P_0$ concentrated at zero. Given the finite-support $P_{k-1}$, choose an integer $n_k>n_{k-1}$, $n_0=0$, at least $2^{k^3}$, so large that
$$
n_k\mathbb E_{P_{k-1}}[(Z_{n_k}-m(P_{k-1}))^2]\le C_{k-1}
$$
for some finite bound valid for all sufficiently large sample sizes. More precisely, fix the risk bound $C_{k-1}$ and its threshold using the assumed rate on $P_{k-1}$. Choose $a_k=\max(k,8\sqrt{C_{k-1}+1})$ **before** picking $n_k$, and enlarge $n_k$ further to ensure $a_k\le n_k^{1/k}$. Move mass
$$
p_k=2^{-k-3}/n_k
\quad\text{from zero to}\quad
x_k=a_k/(\sqrt{n_k}p_k)
$$
to obtain $P_k$. There is always enough mass at zero because $\sum p_k\le1/8$. Let $P_\infty$ be the resulting countable law with all moved masses present.

For every fixed $1\le q<2$,
$$
p_k x_k^q = 2^{(k+3)(q-1)}a_k^q n_k^{q/2-1}
\le 2^{(k+3)(q-1)}n_k^{q/2-1+q/k}.
$$
Eventually the exponent is bounded above by a strictly negative constant, and $n_k\ge2^{k^3}$ makes the sum finite. The lower positive moments follow as well. At $q=2$ the terms equal $2^{k+3}a_k^2$, hence the second moment diverges.

Under $P_{k-1}$ the event $|Z_{n_k}-m(P_{k-1})|\le a_k/(2\sqrt{n_k})$ has probability at least $15/16$ by the risk bound. Couple samples from $P_\infty$ and $P_{k-1}$ by sampling the common latent mixture indices, replacing all draws with index $j\ge k$ by zero in the latter law and using the same internal coins. The probability of any discrepancy through time $n_k$ is at most
$$
n_k\sum_{j\ge k}p_j\le\sum_{j\ge k}2^{-j-3}=2^{-k-2}\le1/8.
$$
Thus the event has probability at least $13/16$ under the **single law** $P_\infty$. Yet its mean exceeds $m(P_{k-1})$ by at least $a_k/\sqrt{n_k}$. Consequently
$$
n_k\mathbb E_{P_\infty}[(Z_{n_k}-m(P_\infty))^2]\ge 13a_k^2/64\longrightarrow\infty .
$$
One can also compare squared errors directly, as in the formal proof. On the event of an identical transcript the two outputs agree, so the sum of the two squared errors is at least half the squared distance between means. This event has mass at least $7/8$. Integrating and multiplying by $n_k$, then subtracting the earlier risk of at most $a_k^2/64$, gives the stronger lower bound $27a_k^2/64$ on the scaled risk under $P_\infty$.

Either bound contradicts the pointwise guarantee. The positive result in the main proof assumes exactly the second-moment convention used by Yu (2015), which also includes bounded deterministic rewards. The negative result concerns a class allowing arbitrary reward distributions. It does not imply that every infinite-variance distribution is individually hard or that every restricted parametric class needs a second moment.
