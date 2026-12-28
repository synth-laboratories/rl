# When the reliability of a proxy reward is uncertain

**Independent mathematical proposal · Human review pending**

[Liu, Sun and Zheng](https://arxiv.org/pdf/2604.12086v1#page=59) suggest comparing a policy with the best robust policy at each possible correlation. For a nonnegative interval, two known-correlation problems and a single convex program suffice to compute the value. When the interval crosses zero, checking only its endpoints can give the wrong policy. Even then one adverse endpoint and one other correlation certify the exact value.

Their final paragraph asks about estimating policy gradients without explicitly estimating occupancy. In the finite simulator model below we use random-length rollouts, equality tests and a running score vector. The estimator is unbiased with finite variance at each smooth instance. An unbounded random sample count matters. The same is true of allowing the variance to depend on the instance.

## 1. Model and source

Use normalized discounted state-action occupancy \(x_i=(1-\gamma)\sum_{t\ge0}\gamma^t\Pr((S_t,A_t)=i)\) in a fixed finite discounted MDP with \(0\le\gamma<1\). The index \(i\) runs over feasible state-action pairs. Restrict the usual flow polytope to occupancies supported by the fixed reference \(b\), which is itself the occupancy of a feasible policy for this same MDP. Write this nonempty compact polytope as \(P\), and drop coordinates with \(b_i=0\). A reward unrestricted off the support makes the worst return \(-\infty\) for a policy visiting any such coordinate. Every \(x\in P\) is realized by normalizing within states, with arbitrary actions at states of zero mass. The resulting discounted balance equations have a unique solution. Allow all randomized stationary policies on this support.

Let \(\langle u,v\rangle_b=\sum_i b_i u_i v_i\), and fix the standardized proxy \(g\) with \(\langle g,1\rangle_b=0,\ \|g\|_b=1\). In the reward class \(\mathcal R_r\) from Eq. (4) of [the paper](https://arxiv.org/pdf/2604.12086v1#page=4), rewards have fixed mean \(M\) and standard deviation \(V>0\) under \(b\) and exact Pearson correlation \(r\) with \(g\). Assume the classes are nonempty for \(r\in I=[l,h]\subseteq[-1,1]\). An interior correlation requires a nonzero residual subspace perpendicular to \(1,g\). The signed case extends the usual positive setting.

The objective of Appendix I, pp. 59–60, is
\[
 J_r(x)=\min_{R\in\mathcal R_r} x^\top R,\qquad
 \mathcal D_I=\min_{x\in P}\max_{r\in I}\{\max_{y\in P}J_r(y)-J_r(x)\}.
\]
Each term minimizes over its own hidden reward. Comparing \(x\) and \(y\) under one common adversarial reward defines another game. The objective above has no extra baseline constraint.

Write
\[
 a(x)=x^\top g,\quad B(x)=\|x/b-1-a(x)g\|_b,\quad s_r=\sqrt{1-r^2},
 \quad f_r(x)=r\,a(x)-s_r B(x).
\]
The quotient is coordinatewise. The fixed-correlation formula in the source gives \(J_r(x)=M+V f_r(x)\). Indeed a standardized reward is \(r g+s_r v\) with \(v\) of unit length perpendicular to \(1,g\) when \(s_r>0\). Minimization aligns \(v\) opposite the residual if it is nonzero. A zero residual gives zero contribution in every direction. For \(s_r=0\) simply take the signed proxy.

Write \(H_r=\max_{P}f_r\) and \(D_r(x)=H_r-f_r(x)\). These are in units of \(V\). Each \(H_r\) is obtained by maximizing \(r a-s_r z\) subject to \(x\in P,\ z\ge\|x/b-1-a g\|_b,\ a=x^\top g\), a second-order cone program. All maxima over fixed compact sets and the original minimax value are attained by continuity.

## 2. Two endpoints for a nonnegative interval

**Theorem 1.** If \(0\le l\le h\le1\), then
\[
 \mathcal D_I / V=
 \min_{x\in P,\ z\ge B(x),\ t\in\mathbb R} t
 \quad\text{subject to}\quad
 H_j - j a(x)+s_j z\le t\quad (j=l,h).
\]
The analogous result holds on a nonpositive interval by reflecting the proxy. To choose a policy, take an endpoint minimizer efficient for increasing \(a\) and decreasing \(B\). One way is to maximize \(a-z\) over the optimal set of the displayed program.

*Proof.* Since \(s_j\ge0\), choose \(z=B(x)\). Efficiency means no \(y\) has \(a(y)\ge a(x)\) and \(B(y)\le B(x)\) with one strict. Any dominating replacement preserves or improves both endpoint constraints. Compactness therefore gives an efficient minimizer, as does the specified tie rule.

For fixed \(y\), set \(d=a(y)-a(x)\) and \(e=B(y)-B(x)\). Its advantage is \(r d-s_r e\). When \(d>0\), efficiency gives \(e>0\) and the advantage is nondecreasing. When \(d\le0,\ e<0\), it is nonincreasing. In the remaining case the advantage is nonpositive, and the challenger \(y=x\) gives zero. Thus on every efficient candidate the two endpoint regrets bound every interior one. The reverse bound is inclusion. ∎

In fact the extra tie rule is optional. For \(l=h\) there is just one benchmark. Otherwise every endpoint minimizer is efficient. A strict dominator would strictly improve at least one endpoint, since \(h>0\) and \(s_l>0\). If the minimax value were zero this would violate nonnegativity. For a positive value, either both constraints become slack or one is slack and one active. In the latter case mix the dominator slightly with an optimizer for the active endpoint. Convexity of regret improves that endpoint and continuity preserves the slack at the other. Either outcome contradicts minimality.

## 3. A two-scenario certificate when the sign is unknown

For \(l<0<h\), reflect signs if necessary so that \(H_h\ge H_l\). Reflection replaces \(g\) by \(-g\) and \([l,h]\) by \([-h,-l]\), preserving all attainable payoffs after relabeling the correlations.

**Theorem 2.** There is \(r_*\in[l,0]\) for which
\[
  \mathcal D_I/V
   = \min_{x\in P} \max\{D_h(x),D_{r_*}(x)\}
   = \max_{r\in[l,0]}\min_{x\in P}\max\{D_h(x),D_r(x)\}.
\]
One scenario can always be chosen as the endpoint with the larger robust benchmark. The other need not be an endpoint. The equality certifies the minimax value. Use the crossing constructed below to obtain a policy, since other minimizers for the selected pair may fare worse on the full interval.

*Proof.* Let \(J=a(P)\), a compact interval containing zero, and put
\[
 \beta(v)=\min_{x\in P:\ a(x)=v} B(x),\qquad
 d_r(v)=H_r-rv+s_r\beta(v).
\]
The minimum is attained. Mixing minimizers proves convexity of \(\beta\). Compactness gives lower semicontinuity, and interpolation with either endpoint gives upper semicontinuity there. In the relative interior use continuity of finite convex functions. A singleton interval is immediate. The reference gives \(\beta(0)=0\), so \(\beta\) is nonnegative and nondecreasing for \(v\ge0\). For each \(v\) its minimizer weakly reduces regret at every correlation.

Let \(v_h\) be the smallest minimizer of \(d_h\). It is nonnegative since \(h>0\), and \(d_h\) is decreasing up to that point by convexity. Let \(L(v)=\max_{r\in[l,0]} d_r(v)\). On \([0,v_h]\) this is continuous and nondecreasing. At zero,
\[
   L(0)=H_l\le H_h=d_h(0).
\]
Indeed for negative correlations, positive \(a(y)\) cannot beat the reference. For \(a(y)\le0\), decreasing \(r\) from zero increases \(r a(y)-s_rB(y)\). At \(v_h\), \(d_h(v_h)=0\le L(v_h)\). Take a crossing \(v_*\) of the two curves and any \(r_*\) attaining the maximum in \(L(v_*)\).

At \(v_*\) no positive correlation can give a larger regret. For a challenger with \(v'>v_*\), its residual is at least \(\beta(v_*)\) by monotonicity, so the largest advantage on \([0,h]\) is at \(h\). For \(v'\le v_*\), its advantage is nonpositive or bounded by its value at zero, by the same sign test as in Theorem 1. Zero is included in \(L\).

Finally, for \(v\le v_*\), \(d_h(v)\ge d_h(v_*)\). For \(v\ge v_*\), \(d_{r_*}(v)\ge d_{r_*}(v_*)\). These terms coincide at the crossing. This proves the lower bound from just two scenarios for **every** candidate. The crossing achieves it against all scenarios. ∎

With real algebraic inputs all feasibility and comparison conditions are semialgebraic, giving an exact method by quantifier elimination. A simpler approximation works without solving for \(r_*\). Grid \(\arcsin r\) at covering radius \(\delta\). For \(C=\max_P\sqrt{a^2+B^2}\le\sqrt{1/\min_i b_i-1}\), each \(f_r(x)\) is \(C\)-Lipschitz in this angle, by the chord bound. Thus the finite-scenario convex program underestimates the value by at most \(2VC\delta\) and any of its minimizers is within that amount of optimal on the full interval. This is an additive guarantee for exact solves.

## 4. Why the second scenario can be interior

Use discount \(1/2\). Choose one of two actions at the first state and then stay in a state with one available action. The occupancy is
\[
 x(p)=(p/2,(1-p)/2,1/2),\qquad 0\le p\le1 .
\]
Put \(q=7/64,\ b=x(q),\ w=x'(p)/b,\ e=(1,1,-1)\). Both \(e,w\) are centered, \(e\) is unit length and they are orthogonal in the reference inner product. Choose \(g=(w/\|w\|_b+e)/\sqrt2\). In units of \(\|w\|_b/\sqrt2\) we have \(a=p-q,\ B=|p-q|\). Measure regret in these units times \(V\).

For \(I=[-1,1]\), the two endpoint regrets are \(p\) and \(1-p\), giving \(p=1/2\) and value \(1/2\) if other correlations are ignored. Against all correlations the unique optimum is
\[
      p_*=15/32,\qquad \mathcal D_{\rm scaled}=17/32 .
\]
For \(p<p_*\) take \(r=1\) and challenger 1. For \(p>p_*\) take \(r=-15/17\) and challenger 0. In both cases the regret exceeds \(17/32\). At \(p_*\) it suffices to compare against 0, \(q\) and 1 since the objective is affine on each side of \(q\). Their advantages are respectively
\[
 (-15r+8s_r)/32,\qquad (23/64)(-r+s_r),\qquad (17/32)(r-s_r).
\]
The first is at most \(17/32\) by Cauchy–Schwarz, the second is strictly smaller, and the last is at most \(17/32\). This proves uniqueness and exhibits an active interior correlation.

## 5. Policy gradients from independent rollouts

We now change the information available to the learner. An exact model was sufficient above. Here we only need independent simulator restarts under the current and reference policies, observable state-action identifiers, the exact standardized proxy, the given constants and access to each current trajectory through the sampled action or its accumulated policy score. No density table is required. In particular the numerical probabilities \(b_i\) may be unknown. Our use of the reference still draws information about occupancy at sampled coordinates.

Assume that the policy \(\pi_\theta\) is continuously differentiable, with fixed local action support, locally uniformly bounded log-probability derivatives on this support and \(x_\theta\ll b\) throughout a neighborhood of the parameter. The initial distribution and dynamics are independent of \(\theta\). One call draws a terminal pair by drawing \(T\) with \(\Pr(T=t)=(1-\gamma)\gamma^t\), then simulating to action \(A_T\). This gives exactly the normalized occupancy distribution. For a current-policy call retain
\[
       S=\sum_{t=0}^{T}\nabla_\theta\log\pi_\theta(A_t\mid S_t).
\]
If its final pair is \(X\), then \(\mathbb E[S\,1_{\{X=i\}}]=\nabla_\theta x_i\) and \(\mathbb E S=0\). Differentiate finite trajectory probabilities first. The discounted series of first derivatives converges locally uniformly by the score bound and the geometric length law. The score has all finite moments.

**A collision sample.** Draw two independent current calls \(X,Y\). If \(X\ne Y\) set \(K=0\). Otherwise count reference calls through the first whose final pair equals \(X\), including that call. Use the result for \(K\). Form
\[
       U=K-1-g(X)g(Y),\qquad A=S g(X),\qquad D=S U ,
\]
where the score belongs to the first call. This needs a constant number of stored state-action pairs. The reference wait has conditional mean \(1/b_X\) when triggered, so
\[
 \mathbb E[K\mid X=i]=x_i/b_i,\qquad
 \mathbb E U=\sum_i x_i^2/b_i-1-a^2=B^2,\qquad
 \mathbb E A=\nabla a,\qquad
 \mathbb E D=\tfrac12\nabla B^2.
\]
For the last equality, condition on the first trajectory to get \(x_X/b_X-1-a g(X)\). The expected number of reference calls per sample is \(1+\chi^2(x\|b)\). All moments of \(K,U,A,D\) are finite because the alphabet is finite, the wait has a geometric tail on each supported coordinate, and the scores have all moments. Each additional rollout uses a fresh length, so by conditioning on whether that call is requested its expected step cost is \(1/(1-\gamma)\).

**Theorem 3.** At every point with \(B>0\), an unbiased estimator of \(\nabla J_r\) with finite second moment and finite expected simulator work is available without an occupancy table or a positive lower bound on \(B\) or on the nonzero \(b_i\). The same estimator at \(B=0\) targets \(V r\nabla a\), the pullback of one valid supergradient in occupancy space.

*Proof.* It suffices to estimate the multiplier
\[
     W(B^2)=\begin{cases}1/B & B>0,\\0&B=0.\end{cases}
\]
We use the [randomized multilevel method](https://arxiv.org/abs/1904.09929) with a threshold to handle the singularity. For \(N\) independent \(U\) samples put
\[
 F_N=\begin{cases}1/\sqrt{\bar U_N}&\bar U_N>N^{-1/4},\\0&\text{otherwise}.\end{cases}
\]
At level zero put \(\Delta_0=F_1\). At level \(j\ge1\) draw \(2^j\) samples. Using the **same** samples for both half means, put
\[
 \Delta_j=F_{2^j}-(F_{2^{j-1}}^{(1)}+F_{2^{j-1}}^{(2)})/2.
\]
Draw one level independently with probabilities \(p_j=(1-2^{-3/2})2^{-3j/2}\) and use \(\widehat W=\Delta_j/p_j\). The expected number of \(U\) samples is \(\sum p_j2^j<\infty\). Both halves can be streamed.

Here are the moment details. For each fixed positive integer \(k\), expanding the \(2k\)-th centered moment of the sample mean gives \(O(N^{-k})\). Every surviving product has no singleton indices and therefore uses at most \(k\) distinct indices. If \(\mu=B^2=0\), use the tenth moment to get
\[
 \mathbb E F_N^2\le N^{1/4}\Pr(|\bar U_N|>N^{-1/4})
         = O(N^{-9/4}).
\]
Hence \(F_N\) converges to zero in mean square, and \(\mathbb E\Delta_j^2=O(2^{-9j/4})\).

For \(\mu>0\), once \(N=2^j\) is large enough, both thresholds are below \(\mu/2\). When both half means lie in \([\mu/2,3\mu/2]\), the second derivative of \(u^{-1/2}\) is bounded there. The linear terms cancel around their midpoint. The squared difference is at most a constant times the fourth power of the difference between the half means. Its expectation is \(O(N^{-2})\). The complement has probability \(O(N^{-3})\) by the sixth moment, and the squared difference there is at most \(4N^{1/4}\). Thus \(\mathbb E\Delta_j^2=O(2^{-2j})\). The same good-event split using the first derivative gives \(F_N\to1/\sqrt\mu\) in mean square.

It follows that \(\sum_j\mathbb E|\Delta_j|<\infty\) and \(\sum_j\mathbb E\Delta_j^2/p_j<\infty\). Telescoping expectations proves unbiasedness and the latter sum gives the finite second moment. Use an independent collision sample to form
\[
          \widehat G_r=V(r A-s_r\widehat W D).
\]
Independence supplies the product mean and a finite second moment. When \(B>0\) the mean is the chain-rule gradient of \(J_r\). At zero residual, zero belongs to the subdifferential of the norm. Choosing it gives the stated supergradient of the concave occupancy objective and the indicated pullback. If the residual derivative is nonzero and \(s_r>0\), an ordinary two-sided policy gradient there need not exist. ∎

This estimates one fixed-correlation gradient. When a unique worst correlation is known for the regret at a policy and the payoff is smooth near it, the sign-reversed gradient applies by the envelope theorem. The sampler does not identify an active correlation or solve the model-free control problem by itself. A finite offline log with no ability to restart or query the reference is a different experiment.

## 6. Limits of the simulation model

**No fixed sample bound in general.** Let \(\gamma=1/2\). At the first state choose \(+\) or \(-\), then go to a left or right absorbing state with one action. The probability of left is \(p\) under \(+\) and \(1-p\) under \(-\). The unknown parameter \(0<p<1\) is available only via simulation. A uniform reference gives \(b_i=1/4\) on the four pairs, independent of \(p\). The standardized proxy is \((1,1,-1,-1)\). Put the current probability of \(+\) at \(1/2+z\), with \(0<z<1/2\). Then \(a=0\), and
\[
           B=z\sqrt{2(1+(2p-1)^2)}.
\]
Take \(r=0,V=1\). The derivative with respect to \(z\) is the negative of the square root. Any adaptive estimator with at most \(N\) informative transitions and integrable output has polynomial expectation of degree at most \(N\) in \(p\). Feed it a padded list of \(N\) Bernoulli coins and complement results as required by the actions. Conditional on that list all remaining randomness is independent of \(p\). A polynomial cannot square to the displayed quadratic, whose two complex roots are simple. This excludes exact unbiasedness with any fixed cap, even when the reference is known.

**A sharp statistical difficulty at a vanishing residual.** Again take discount \(1/2\). Use four first-state actions. The first pair have left probabilities \(p,1-p\), and the other pair lead deterministically to opposite sides. Take the uniform reference, so that \(b\) is \(1/8\) on each initial action and \(1/4\) on each absorbing pair. Set \(g=(2,-2,0,0,0,0)\). Perturb the initial action probabilities by \((z,-z,\theta,-\theta)\), with fixed \(0<z<1/4\) and small \(\theta\). Now \(a=2z\) and
\[
       B^2=4\theta^2+2(z(2p-1)+\theta)^2 .
\]
At \(\theta=0,\ r=0,\ V=1\) the gradient is \(-\sqrt2\,\operatorname{sign}(2p-1)\) for \(p\ne1/2\).

Take \(p_\pm=1/2\pm\delta\), \(0<\delta\le1/4\). An algorithm can simulate every call using at most one new informative Bernoulli coin per episode. With \(N\) total informative coins the relative entropy of the two transcript laws is at most
\[
 \mathbb E_+ N\ \mathrm{kl}(p_+,p_-)
  =\mathbb E_+ N\ 2\delta\log\frac{1+2\delta}{1-2\delta}
  \le 16\delta^2\mathbb E_+ N .
\]
This follows by summing conditional log likelihoods up to the stopping time. Increments are bounded and expected length is finite. The reverse bound uses \(\mathbb E_- N\). For any unbiased output \(Z\), writing the difference of densities as the product of the sum and difference of square roots gives
\[
  8\le 2(\mathbb E_+ Z^2+\mathbb E_- Z^2)
                 \,16\delta^2\min(\mathbb E_+N,\mathbb E_-N).
\]
Here the integrated squared difference of the square roots is bounded by relative entropy, using \(-\log y\ge1-y\). In particular bounded expected work forces a second moment diverging at least as fast as \(\delta^{-2}\) along this family.

At \(p=1/2\) the residual is \(\sqrt6\,|\theta|\), so the ordinary gradient fails to exist at the evaluation point. In the two-hypothesis experiment with the separation \(\delta\) supplied and error probability at most \(1/4\), deciding just the gradient sign takes order \(\delta^{-2}\) informative calls. The lower bound follows by applying the same density inequality to the indicator of the reported sign, whose expectations differ by at least \(1/2\). Taking a majority of \(\lceil\delta^{-2}\rceil\) independent coins suffices by the variance bound \(1/(4N)\) for their mean. Run the reference policy to its first transition, retaining the episodes that take either informative action and complementing the observation for the second action. This uses two episodes per retained coin in expectation. Thus the pointwise finiteness in Theorem 3 coexists with a concrete prediction about the cost of resolving the direction of learning near a singularity.

These are information and estimation results in finite models. The estimator can have large variance and the reference wait can be prohibitive. No convergence rate for neural policy optimization is implied.
