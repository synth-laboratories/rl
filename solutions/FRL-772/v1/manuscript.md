# What optimal values forget about exploration

**FRL-772 · Research manuscript · Human review pending**

**No.** Among rate-optimal compressions, the information ratio of value-equivalent sampling can be arbitrarily large in a two-state, two-action, two-step problem. This happens at zero distortion with outputs in the support of the prior. At a fixed positive distortion in a one-state, four-action bandit, **every** minimizing channel can have arbitrarily large ratio with strictly positive information. A separate example gives a strict numerical counterexample to the published regret comparison. We derive a bound on actual regret by comparing the entire learning process with a single reference variable. The algorithm can still change its compression every episode.

The planning question has different answers depending on who chooses the tests. With full knowledge of a discounted model, exactly **one stochastic policy per action** suffices in the worst case, with explicit stability to value error. Without such knowledge, an arbitrary menu of deterministic policies can miss a single sequence of actions. Even stochastic tests chosen in advance can require exponentially many profiles at finite precision. With a sufficiently precise oracle for a policy’s full value vector, adaptive discovery takes polynomially many queries at fixed discount and positive target accuracy.

## 1. The two draws

We use [Arumugam and Van Roy, NeurIPS 2022, §§3–5](https://papers.nips.cc/paper_files/paper/2022/file/3b18d368150474ac6fc9bb665d3eb3da-Paper-Conference.pdf#page=4). Condition throughout on the observed history before one episode. All logarithms are natural. The real model \(M\) has a posterior on finite-horizon MDPs with a common start distribution, horizon \(H\), state and action alphabets, and deterministic rewards in \([0,1]\). No independence between different rows of the model is assumed. Let \(Q_M\) denote the entire optimal action-value table, including every time and state. Write \(v_M\) for the optimal expected return from the start distribution. A target \(Z\) comes from a channel applied to \(M\). For the optimal-table distortion the rate is
\[
 R(D)=\inf\{I(M;Z)\mid \mathbb E\|Q_M-Q_Z\|_\infty^2\le D\}.
\]
The reproduction alphabet in Eq. (1) consists of admissible models. The result at zero distortion below even allows an alphabet restricted to the prior support.

Algorithm 2 draws a fresh posterior model and applies the channel to it. Equivalently the acting model \(W\) is independent of \((M,Z)\) and distributed as \(Z\). Its policy \(\pi_W\) is optimal in \(W\) at every time and state. The trajectory \(\tau\) is produced by acting in \(M\). It includes the actions, the rewards and the terminal state. Define
\[
 \Delta_Z=\mathbb E[v_Z-V_Z^{\pi_W}],\qquad
 \Delta_M=\mathbb E[v_M-V_M^{\pi_W}],\qquad
 J=I(Z;\tau,W)=I(Z;\tau\mid W).
\]
The ratio in the [paper, p. 7](https://papers.nips.cc/paper_files/paper/2022/file/3b18d368150474ac6fc9bb665d3eb3da-Paper-Conference.pdf#page=7) is \(\Delta_Z^2/J\). Our main negative examples have \(J>0\). We distinguish a guarantee for every rate-optimal channel from one for a specific rule for selecting an optimizer.

## 2. A bit and a visit

**Proposition 1.** There is no finite prior-independent upper bound on the displayed ratio for all optimal channels, even when \(H=S=A=2\) and \(D=0\).

Start in \(g\). In each row of the transition table the next state is \(b\) with probability \(P\) and \(g\) otherwise. There are two actions, 0 and 1. Pay \(u=1/2\) in \(g\) under either action. In \(b\), pay \(u\) for matching a fair bit \(B\) and zero otherwise. The bit is independent of \(P\). Let \(q=\mathbb E P\).

The optimal final payoff is \(u\) in both states. Thus \(Q_M\) is the immediate reward table at step two and that same table plus \(u\) at step one. It determines \(B\) exactly and has no dependence on \(P\). Every zero-distortion channel must reveal \(B\), hence costs at least \(\log 2\). A channel that keeps \(B\) and replaces every reach probability by a fixed \(x\) attains this rate.

The acting draw guesses an independent bit at \(b\). Conditional on that draw, every state transition is independent of \(B\), and a visit to \(b\) at step two identifies \(B\) through the observed reward. The transition after the second action can reveal more about \(P\), which is independent of the bit. It adds no information about the target. Therefore
\[
 J=q\log 2,\qquad \Delta_Z=x/4,\qquad \Delta_M=q/4.
\]
Take \(0<t<1/2\), let \(P=1/2\) with probability \(t\) and \(P=t\) otherwise, and set \(x=1/2\). Both target models have positive prior probability. We have \(t<q=3t/2-t^2<2t\), so the ratio \(1/(64q\log 2)\) diverges as \(t\) decreases to zero. This proves the proposition. An extension to general priors that includes these finite instances inherits the obstruction.

**A second choice of optimizer.** In the same prior take \(x=t\). This changes neither the acting policy distribution nor its true loss. Now \(\Delta_Z=t/4<q/4=\Delta_M\). For \(K=1,D=0\), Theorem 4 of the paper would require the reverse inequality. The equality at the end of [Supplement, Appendix I, p. 17](https://papers.nips.cc/paper_files/paper/2022/file/3b18d368150474ac6fc9bb665d3eb3da-Supplemental-Conference.pdf#page=17) replaces the sampled policy by the one optimal for the target inside a return evaluated in \(M\). The two policies have the same marginal. Their joint laws with \(M\) differ. In this example the latter policy has zero true regret, while the former has regret \(q/4\). The same step appears in [arXiv v2, p. 38](https://arxiv.org/pdf/2206.02072v2#page=38).

## 3. Positive distortion without a zero denominator

Let \(0<e<1/2\), \(0<x\le 1/2\). Flip the true bit with independent probability \(e\) to obtain \(C\). In the target every row reaches \(b\) with probability \(x\). Give both actions at \(g\) reward
\[
 u+ue\, x/(1-x).
\]
At \(b\) pay \(u(1-e)\) for matching \(C\) and \(ue\) otherwise. These are admissible rewards. The adjustment at \(g\) is at most \(ue\). Every first-step action has optimal expected continuation
\[
 (1-x)(u+ue\,x/(1-x))+xu(1-e)=u.
\]
Thus the two optimal tables differ by the immediate reward error at both times. The largest error is \(ue\) on a correct bit and \(u(1-e)\) on a flip. The expected squared distortion is \(D_e=u^2 e(1-e)\).

**Rate optimality over the full model alphabet.** Write \(h\) for binary entropy in nats. For any reproduction \(Y\) put \(p_Y=\Pr(B=1\mid Y)\). The terminal reward for action 1 at \(b\), divided by \(u\), estimates \(B\). Its conditional squared error equals \(p_Y(1-p_Y)\) plus a squared bias. Consequently feasibility at \(D_e\) implies \(\mathbb E[p_Y(1-p_Y)]\le e(1-e)\).

For completeness, \(h(p)\) as a function of \(v=p(1-p)\) is increasing and concave. On \(0<p<1/2\) its slope is
\[
 s(p)=\frac{\log(1-p)-\log p}{1-2p}.
\]
The derivative of \(s\) is \(-N(p)/[p(1-p)(1-2p)^2]\), where
\[
 N(p)=1-2p-2p(1-p)(\log(1-p)-\log p).
\]
Here \(N(1/2)=0\) and \(N'(p)=-2(1-2p)(\log(1-p)-\log p)\le0\). Reflection and continuity include the endpoints. Applying the support line at \(e(1-e)\) gives \(\mathbb E h(p_Y)\le h(e)\). Data processing now gives
\[
 I(M;Y)\ge I(B;Y)\ge \log 2-h(e)=R_e.
\]
The proposed channel attains equality because it depends on \(M\) only through \(B\), and the posterior error conditional on either output bit is \(e\).

**Proposition 2.** At each such distortion, the ratio is unbounded over priors. Furthermore the numerical upper bound in Corollary 2 of the paper can be strictly smaller than the actual Bayesian regret, even with a strictly positive finite ratio.

Indeed the same observation calculation gives
\[
 J=qR_e,\qquad \Delta_Z=x(1-2e)/4,\qquad \Delta_M=q/4.
\]
A visit reveals \(B\), leaving entropy \(h(e)\) about \(C\). Without a visit the entropy is \(\log 2\). For the first claim take \(x=1/2\) and the priors of Proposition 1. For the second claim set \(K=1\), \(P=q=1/2\) deterministically, \(x=1/64\), \(e=1/1024\) and \(\Gamma=\Delta_Z^2/J\). The acting policy is forced to guess its bit at \(b\) even if optimality is required only from the initial state. The proposed right side in [Corollary 2, p. 9](https://papers.nips.cc/paper_files/paper/2022/file/3b18d368150474ac6fc9bb665d3eb3da-Paper-Conference.pdf#page=9) is
\[
 \sqrt{\Gamma R_e}+6\sqrt{D_e}
 =\Delta_Z/\sqrt q+6\sqrt{D_e}
 <1/128+6/64<1/8=\Delta_M.
\]
This uses the full reconstruction alphabet. Proposition 1 already establishes the zero-distortion obstruction using two representatives from the support. Neither example requires model misspecification in the real environment.

## 3a. Can a better choice of compressor always rescue the ratio?

**No. Proposition 2a.** Fix one state, one step, four actions and \(D=1/4096\). For every finite bound there is a six-point prior for which **every** minimizing channel exceeds that bound, with strictly positive information. At the limiting prior every minimizer has zero information and strictly positive loss. This holds for the optimal-table distortion and for Bellman tests containing the four pure actions.

At one step with a fixed transition the model is its vector of rewards. The two candidate best actions are easy to distinguish when the right signal is available. The other two are always worse. They matter because a compression minimizing maximum reward error must spend its information on them. The following construction forces the sign preferred by the compressed model to be almost independent of the sign revealed by playing either competitive action.

**The source.** Write
\[
 \omega=2^{-24},\quad e=\frac{\omega}{1+\omega},\quad
 d=\frac1{64},\quad \delta=\frac1{16},\quad
 \tfrac12\le p\le\tfrac35.
\]
Set
\[
 b=\frac{p-\omega[1+(1-p)d]}{p+\omega},\qquad
 c=\sqrt{(1+d+b)^2-4b},\qquad
 \lambda=\frac{6\log 2}{b}.
\]
Directly \(1-10^{-5}<b<1,\ 1/4<c<.26,\ 4<\lambda<5\). Indeed
\(1-b=\omega[2+(1-p)d]/(p+\omega)\) and
\(c^2=(1-b)^2+2d(1+b)+d^2\). In particular \(2\lambda c^2<1\) and \(\exp(-4\lambda b)=\omega\).

Let \(B,U\) be independent fair signs and let the independent sign \(T\) equal \(+1\) with probability \(p\). In centered coordinates the source vector \(X\) is
\[
 \begin{array}{c|c|c}
 T & X &\text{probability of the group}\\ \hline
 +1 &(0,\delta B,0,B)&p\\
 -1 &(0,-\delta B,cU,(1+d)B)&1-p.
 \end{array}
\]
The actual rewards are \((3/4,3/4,1/4,1/4)+\ell X\). Apply the same coordinate transformation to reconstructions, so that actual squared distortion is \(\ell^2\|X-y\|_\infty^2\).

Flip \(B\) independently with probability \(e\). For the resulting sign \(\sigma\), output \(y_\sigma=(0,\delta\sigma,0,b\sigma)\). In row \(i\) of the six-point source, the squared error for the correct sign is \(a_i=(1-b)^2\) if \(T=+1\), and \(a_i=c^2\) otherwise. In the second case \(c\) dominates both \(2\delta\) and \(1+d-b\). A sign error adds exactly \(4b\) in either case. Write
\[
 D_p=p(1-b)^2+(1-p)c^2+4be,\qquad
 \ell=\frac{1}{64\sqrt{D_p}}.
\]
Then \(1/40\le D_p<1/25\), so \(5/64<\ell<1/8\). All the rewards above lie in \([0,1]\). The channel attains actual distortion \(D\) and costs \(\log 2-h(e)\) nats.

**Certifying the entire optimizer set.** For source point \(x_i\) of mass \(\mu_i\), put
\[
 d_i(y)=\|x_i-y\|_\infty^2,\quad
 Z_i=\frac{\exp(-\lambda a_i)}{2(1-e)},\quad
 u_i(y)=\frac{\mu_i\exp(-\lambda d_i(y))}{Z_i},\quad
 F(y)=\sum_i u_i(y).
\]
We use [Csiszár's dual bound as stated by Kostina and Verdú, Appendix C, Theorem 41, Eqs. (253)–(254)](https://arxiv.org/pdf/1102.3944v3#page=21). Here the equality conditions are important. For any output law, let \(\nu_y\) be the posterior on the six input points. Expansion of relative entropy gives
\[
 I(X;Y)=-\lambda\,\mathbb E d_X(Y)-\sum_i\mu_i\log Z_i
   +\mathbb E\!\left[D_{\rm KL}(\nu_Y\|u(Y)/F(Y))-\log F(Y)\right].
\]
We prove \(F(y)\le1\) for **all** outputs below. Thus the rate at cost at most \(D_p\) is at least
\(-\lambda D_p-\sum_i\mu_i\log Z_i=\log(2(1-e))+e\log\omega=\log2-h(e)\).
The explicit channel attains the bound. Conversely every minimizer has tight cost and satisfies \(F(Y)=1,\ \nu_Y=u(Y)\) almost surely. These conclusions allow arbitrary Borel output laws.

**Where the bound is tight.** By reflection in coordinates two and four take \(y=(x,y_2,s,z)\) with \(z\ge0\). Bound the errors for \(T=+1\) and for \(T=B=-1\) using only coordinate four. For \(T=-1,B=+1\), use coordinate three. Its mean likelihood satisfies
\[
 \tfrac12\sum_{\pm}\exp[-\lambda(s\pm c)^2]
 =\exp[-\lambda(c^2+s^2)]\cosh(2\lambda cs)
 \le\exp[-\lambda c^2-\lambda(1-2\lambda c^2)s^2].
\]
The inequality follows termwise from the power series. Consequently \(F(y)\le(1-e)[1-p+f(z)]\), where
\[
 f(z)=p\exp\{\lambda[(1-b)^2-(z-1)^2]\}
     +p\exp\{\lambda[(1-b)^2-(z+1)^2]\}
     +(1-p)\exp\{\lambda[c^2-(z+1+d)^2]\}.
\]
This function has its unique maximum on \(z\ge0\) at \(b\), of value \(p+\omega\). Here are explicit estimates.

* For \(0\le z\le4/5\) the three exponents are bounded above by \(-3/20,-3,-3\) respectively. Thus \(f(z)\le p(20/23+2/19)<p\), using \(\exp(3)>19\) and \(1-p\le p\).
* For \(4/5\le z\le1\) put \(t=z-b\), so \(|t|\le1/5\). Factoring out \(\omega\) from the two remote terms leaves
\[
 f(b+t)=p\exp(X)+\omega[p\exp(Y_0)+(1-p)\exp(Y_d)],
 \quad X=\lambda t[2(1-b)-t],\quad
 Y_j=\lambda t[-2(1+b+j)-t].
\]
Here \(|X|\le1.1|t|\) and \(|Y_j|\le23|t|\). For \(M\ge\max(1,\exp x)\) one has \(\exp x\le1+x+Mx^2\). Indeed \(\exp x-1\le x\exp x\), and we bound the right side using \(\exp x\ge1+x\) for \(x\le0\), or the first inequality again for \(x>0\). Use \(M=2\) for \(X\) and \(M=243\) for \(Y_j\). The remainders are at most \(3t^2,130000t^2\) respectively. The linear terms cancel by \(p(1-b)=\omega[1+b+(1-p)d]\). Hence
\[
 f(b+t)\le p+\omega-
 \big[p(\lambda-3)+\omega(\lambda-130000)\big]t^2.
\]
The bracket is positive. Equality at \(t=0\) follows directly from the exact formula.
* Beyond 1 the three terms are nonincreasing.

This proves \(F\le(1-e)(1+\omega)=1\). Equality forces \(z=b\), \(s=0\) and the first two errors at \(T=B=+1\) to be at most \(1-b\). Conversely these conditions suffice. In particular \(2\delta+(1-b)<c\), so neither of the first two errors spoils the bound for the masked group. Restoring the reflection gives exactly two rectangles
\[
 E_\sigma=\{y:\ |y_1|\le 1-b,\ |y_2-\delta\sigma|\le 1-b,\ y_3=0,\ y_4=b\sigma\}.
\]
Every point in either rectangle is feasible and incurs the same six errors as its center.

**Decisions under every optimum.** On \(E_\sigma\) the posterior weights are \(2(1-e)\mu_i\) for \(B=\sigma\) and \(2e\mu_i\) otherwise. The prior bit is fair, so the output sign is fair. Conditional on its sign the remaining coordinates of the output give no further information about the source. Thus every minimizer is the binary flip followed by an arbitrary sign-dependent randomization inside the indicated rectangle. The first two arms are strictly above the others there. The positive sign uniquely chooses arm two and the negative sign uniquely chooses arm one. Their gap is at least \(\ell(\delta-2(1-b))>3\ell/50\).

The acting sign is independent and fair. In actual rewards the first arm is constant and the second reveals \(BT\). This sign is fair and differs from the target sign with probability \(q=e+(1-2e)(1-p)\) conditional on any target in its rectangle. The complete information and losses therefore satisfy
\[
 J=\tfrac12[\log2-h(q)],\qquad
 \Delta_Z>3\ell/100,\qquad \Delta_M=\ell\delta/2.
\]
At \(p=1/2\), \(J=0\). For \(p>1/2\) it is strictly positive, and the elementary bound \(\log u\le u-1\) gives
\(J\le 2(q-1/2)^2\le2(p-1/2)^2\).
Thus even the best selection rule at this positive distortion cannot bound the ratio uniformly. The same holds for \(\Delta_M^2/J\). This is a first-episode obstruction. The agent can learn the true better arm from one play of arm two, so this example alone gives no persistent lower bound on regret.

## 3b. The two meanings of support

The paper takes all reward and transition tables as its model alphabet and permits any prior. Two other readings of support yield the same obstruction.

**Restrict the output to points with positive mass.** In §3a replace \(b\) by 1 everywhere, use \(c^2=(2+d)^2-4\), and recompute \(\lambda,\ell\) from the same formulas. The two output centers are now the \(T=+1\) source points. Every admissible output has \(|z|\ge1\). The argument for the interval from \(4/5\) to 1 is unnecessary. On \([1,\infty)\) the displayed \(f\) has its unique maximum at 1 with value \(p+\omega\). The same dual bound therefore applies on the entire restricted alphabet. Equality forces the two centers, and posterior balance forces the flip channel. The same information formula and divergence follow.

**Require full topological support.** Return to the original §3a parameters. Fix \(p>1/2\) and mix the actual six-point prior with a weight \(\alpha>0\) of uniform noise on the entire reward cube. Keep the distortion budget \(D\) unchanged. For sufficiently small \(\alpha\), every minimizing channel has information gain as close as desired to the strictly positive number in §3a, and retains the same lower bound on loss up to an arbitrarily small error. Taking \(p\) close enough to \(1/2\) first and then choosing \(\alpha\) proves the claim with a full-support prior.

Here are the details. Minimizers exist by weak compactness of joint laws with fixed first marginal, continuity of distortion and lower semicontinuity of relative entropy on compact metric spaces. The mixture indicator \(C\) is determined almost surely by the source. Let \(C=0\) denote the six-point part, and use \(I_i\) for mutual information between the true reward table and the output conditional on \(C=i\). Let \(R_*=\log 2-h(e)\). On \(C=1\) use a constant feasible output, costing at most 1 in squared distance. On \(C=0\) reduce the flip probability by \(\alpha/[(1-\alpha)4b\ell^2]\). For sufficiently small \(\alpha\) this is possible, is feasible in the mixture, and its conditional information tends to \(R_*\). The total rate is at most \(R_*+o(1)\), since \(I(C;Y)\le h(\alpha)\).

For any optimal law the core cost is at most \(D/(1-\alpha)\) in actual units. The dual identity gives
\[
 I_0\ge R_*-\frac{\lambda\alpha D}{\ell^2(1-\alpha)}
     +\mathbb E\!\left[D_{\rm KL}(\nu_Y\|u(Y)/F(Y))-\log F(Y)\mid C=0\right],
\]
where the posterior \(\nu\) also conditions on \(C=0\). By the chain rule the total rate is \(I(C;Y)+(1-\alpha)I_0+\alpha I_1\). Writing \(S\) for the displayed expected slack and \(e_\alpha\) for the reduced flip probability, we have for every optimizer
\[
 (1-\alpha)S+\alpha I_1
 \le h(\alpha)+(1-\alpha)[h(e)-h(e_\alpha)]+\lambda\alpha D/\ell^2 .
\]
Both nonnegative terms on the left therefore tend to zero uniformly.

On \(C=0\) the output approaches the two rectangles in probability by compactness and continuity of \(F\). Label it by the nearer rectangle, breaking any tie deterministically. By Pinsker and continuity of \(u/F\), the posterior on the six points approaches the prescribed posterior for that sign in mean total variation. Averaging the posterior on \(B\) forces both label frequencies to approach \(1/2\). Thus the independent actor selects each competitive arm with probability tending to \(1/2\), since the preferred arm is strict throughout each compact rectangle. Bounded losses and the uniform gap there give \(\liminf\Delta_Z\ge3\ell/100\).

Conditional on \(C=0\), \(I(Y;\tau\mid W,C=0)=\sum_a\Pr(A=a)I(Y;R_a\mid C=0)\). The acting draw and any randomized tie breaking are fresh and independent of the coupled source and target. The first arm is constant, the second exposes the sign \(BT\), and any other arm can convey at most \(\log6\) nats. Continuity of entropy on a finite simplex and the posterior convergence just proved give \(I(Y;\tau\mid W,C=0)\to[\log2-h(q)]/2\). The term weighted by \(\alpha\) for \(C=1\) is bounded by \(\alpha I_1\) by data processing, since \(W\) is an independent draw. Removing \(C\) from the conditioning changes information by at most \(h(\alpha)\). For fixed \(p>1/2\) we can therefore keep the gain between half and twice its positive core limit, uniformly over the choice of optimizer. The argument avoids assuming continuity of mutual information for real-valued observations.

## 4. Which information budget can be spent?

There is an independent issue with reoptimizing at a fixed positive distortion. A channel feasible in conditional expectation before observing a trajectory need not satisfy the same constraint at every resulting posterior.

**Proposition 3.** In the setting of [Supplement, Appendix E, Lemma 5, pp. 8–9](https://papers.nips.cc/paper_files/paper/2022/file/3b18d368150474ac6fc9bb665d3eb3da-Supplemental-Conference.pdf#page=8), the expected next rate can strictly exceed the current rate even when the target information gain is zero.

Use a one-state, one-step problem with two deterministic actions. With probability \(1/2\) the rewards are \((1,1/2)\). Otherwise they are \((3/4,B)\), where \(B\) is conditionally fair. The Bellman-test distortion with both pure actions and the optimal-table distortion both reduce to squared maximum reward error. The transition is fixed. At \(D=1/8\) the constant target \((1,1/2)\) achieves rate zero, since the squared error is zero in the first branch and \(1/4\) in the second. Its unique best action reveals the branch. The second posterior has a fair bit as its second reward, with minimum squared error \(1/4\) under independent reconstruction. By §3 its rate at \(1/8\) is \(\log 2-h(e)>0\), with \(e=(1-1/\sqrt 2)/2\). The first reward can be reconstructed exactly. Thus the expected next rate is positive. At the contested step of Lemma 5 the tower property controls only the average of the conditional distortions.

There is also a two-episode consequence for Theorem 2 **when the hypothesis is written as \(\Delta_Z^2\le\Gamma J\)**, equivalently counting zero loss with zero information as ratio zero. In the second episode reproduce the point posterior exactly, or on the uncertain branch use the optimal binary channel with outputs \((3/4,e)\) and \((3/4,1-e)\). Its two strict optimizers differ. Its latent expected loss is \((1-2e)/4\), and its information gain is \((\log 2-h(e))/2\). A common finite \(\Gamma\) therefore exists. Expected total latent regret is positive, although the proposed bound uses the zero initial rate. The claim about Lemma 5 itself uses no convention about ratios. Neither does Proposition 2.

## 5. A bound on actual regret

Let \(S,A\) now denote the state and action counts. Define \(B_H=H+H(H+1)/2\). Fix a reference \(U\) from a channel of the initial real model \(M\), independent of the algorithm and trajectory randomization given \(M\). The learner never needs to receive \(U\). Its distribution conditional on history will change by inference. Its defining channel stays fixed. At every history let \(Z\) be an arbitrary current target from \(M\) and \(W\) a fresh draw with the same conditional marginal as \(Z\), independent of \((M,U,Z)\) given the recorded history. The learner samples from this history alone, has no access to \(U\) and acts by \(\pi_W\). Its conditional target distortion is at most \(D\). Put
\[
 D_0=\mathbb E\|Q_U-Q_M\|_\infty^2,\quad
 d_{0,k}=\mathbb E_k\|Q_U-Q_M\|_\infty^2,\quad
 d_k=\mathbb E_k\|Q_Z-Q_M\|_\infty^2 .
\]
Use standard Borel models and channels with measurable optimal policies. Finite-support priors suffice for the basic counterexamples and the elementary matrix proof below. Section 3b also considers a continuous prior.

**Theorem 4 (fixed reference, adaptive learner).** Let \(r\le HSA+2\) be an upper bound on the dimension of the space spanned in the reference variable by \(1,v_U\), and the coordinate functions
\[
 g_{U,h}(s,a)=\max_{a'}Q_{U,h}(s,a')-Q_{U,h}(s,a).
\]
A global span bound also bounds the conditional spans almost surely. With \(J_{U,k}=I_k(U;\tau_k\mid W)\), actual conditional regret satisfies
\[
 \Delta_{M,k}\le B_H\sqrt{r J_{U,k}/2}
 +\big[(2H-1)\sqrt r+2H+1\big]\sqrt{d_{0,k}}
 +2H\sqrt{d_k}.
 \tag{1}
\]
Consequently
\[
 \mathrm{BayesRegret}(K)
 \le B_H\sqrt{r K I(U;M)/2}
 +K\big[(2H-1)\sqrt r+2H+1\big]\sqrt{D_0}
 +2HK\sqrt D .
 \tag{2}
\]
Using \(r=HSA+2\) and taking the infimum over reference channels with initial expected distortion at most a separately chosen budget \(D_0\) replaces \(I(U;M)\) by \(R_1(D_0)\). One can choose a different scale for the comparison and for the learner.

**The statistic.** Work at one history and omit the episode index. Let \(X(\tau)\) be the vector of visit indicators for the time, state and action triples. Write \(R(\tau)\) for the actual sum of rewards. For a row value \(u\), define
\[
 F_u(\tau)=R(\tau)+g_u\cdot X(\tau).
\]
It belongs to \([0,B_H]\). For fixed real \(M\) and any policy, the finite-horizon performance difference identity gives
\(\mathbb E[F_M(\tau)\mid M,W]=v_M\). Indeed the optimal action value at each visited pair is conditional expected reward plus the next optimal value, with zero terminal value.

For \(F_u-v_u\), the expected first optimal state value cancels against \(v_u\) since the start law is common. The first action-value error costs at most \(\|Q_M-Q_u\|_\infty\). The \(H-1\) following gap errors cost at most twice that each. Conditional on \(U=u,W=w\) the distribution of \(M\) is its posterior given \(u\), because the acting draw is independent. Thus
\[
 \left|v_u-\mathbb E[F_u(\tau)\mid U=u,W=w]\right|
 \le (2H-1)\mathbb E[\|Q_U-Q_M\|_\infty\mid U=u].
 \tag{3}
\]

**The matrix.** Let \(r_w=\mathbb E[R(\tau)\mid W=w]\) and \(\phi_w=\mathbb E[X(\tau)\mid W=w]\). Form
\[
 L(u,w)=v_u-r_w-g_u\cdot\phi_w.
\]
Its column functions lie in the space of dimension at most \(r\) specified above. Let \(\|L\|_2\) denote root mean square under the product of the two marginal laws. Apply (3), conditional Jensen, and Pinsker's inequality comparing the law of \(\tau\) given \(u,w\) with the law given \(w\). The expectation of the conditional KL divergence is \(J_U\). The triangle inequality gives
\[
 \|L\|_2\le B_H\sqrt{J_U/2}+(2H-1)\sqrt{d_0}.
 \tag{4}
\]
This argument allows the reference to carry much less information than the full transition model.

**Why the diagonal is useful.** Take two independent copies of the conditional pair \((U,Z)\), use the first copy's reference and the second copy's acting component, and weight the matrix on both sides by square roots of the pair probabilities. Its Frobenius norm equals \(\|L\|_2\). Its trace is \(\mathbb E L(U,Z)\), where the two variables in this expectation are coupled. For a matrix of rank at most \(r\), the absolute trace is bounded by \(\sqrt r\) times its Frobenius norm. This is the trace argument of [Russo and Van Roy, §§6.3 and 6.5](https://arxiv.org/pdf/1403.5341#page=18) applied to a trajectory statistic with a label-dependent gap correction.

For general labels, choose an orthonormal basis \(b_1,\dots,b_l\) of the finite span of the row functions in \(L^2(U)\). Write \(L(u,w)=\sum_i b_i(u)c_i(w)\). This expansion comes from expanding finitely many functions of \(u\) alone. It holds outside a single null set in \(u\), hence also for the paired law. Cauchy–Schwarz gives
\[
 |\mathbb E L(U,Z)|\le
 \Big(\mathbb E\sum_i b_i(U)^2\Big)^{1/2}
 \Big(\mathbb E\sum_i c_i(Z)^2\Big)^{1/2}
 =\sqrt l\,\|L\|_2 .
\]
This avoids evaluating arbitrary almost-everywhere representatives on a diagonal.

The occupancy \(\phi_z\) uses the real posterior with policy \(\pi_z\) fixed. Every supported action of that policy is greedy for \(Q_z\). Each corresponding \(g_u\) is at most \(2\|Q_u-Q_z\|_\infty\), regardless of how a state was reached. Since the occupancy has mass \(H\),
\[
 0\le \mathbb E[g_U\cdot\phi_Z]
 \le 2H(\sqrt{d_0}+\sqrt d).
\]
The true and reference optimal start values differ in expectation by at most \(\sqrt{d_0}\). Since \(W\) and \(Z\) have the same marginal, \(\mathbb E r_Z\) is the algorithm's actual expected return. These comparisons and (4) prove (1).

**Across episodes.** Conditional on the recorded history and an entire trajectory, the acting draw is independent of \(U\). The trajectory likelihood factors into policy probabilities using \(W\) and environment probabilities using \(M\). Equivalently, reveal actions one at a time. Each action updates the conditional law of \(W\) alone, and each ensuing observation updates that of \((M,U)\) alone. This conditional independence also follows by that induction for arbitrary reward laws. The actions must be included in the record. Since \(W\) was independent of \(U\) before the episode,
\[
 J_{U,k}=I_k(U;\tau_k,W)=I_k(U;\tau_k).
\]
Summing expectations gives \(I(U;\tau_1,\ldots,\tau_K)\le I(U;M)\) by chain rule and data processing. Tower gives \(\mathbb E d_{0,k}=D_0\). Cauchy–Schwarz applied to (1) yields (2). This use of tower never requires pointwise feasibility of a reoptimized reference after an observation.

For instance, one may quantize the prior optimal tables into cubes of side \(\rho>0\) and choose an admissible representative in each occupied cube. There are at most \((1+\lfloor H/\rho\rfloor)^{HSA}\) cubes using integer parts of coordinates divided by \(\rho\). Thus \(R_1(\rho^2)\le HSA\log(1+\lfloor H/\rho\rfloor)\). Taking \(\rho=1/\sqrt K\) gives a prior-independent, explicit bound of order \(\sqrt{K\log(1+H\sqrt K)}\) at fixed finite dimensions when the learner has zero distortion. The dimension and horizon factors in (2) are not asserted optimal.

## 6. What happens if we choose the optimizer?

**All exact channels.** At a fixed history, take the reference to be the active label \(Z\) itself, coupled identically for the two roles in the proof of (1). For any zero-distortion channel, \(d_0=d=0\) and \(J_U=J\). This gives
\[
 \Delta_M^2\le \tfrac12 B_H^2(HSA+2)J .
\]
The same proof only needs a finite span of the optimal gap functions and a well-defined occupancy integral. For example if \(g_{u,h}(s,a)=\sum_{j=1}^l b_j(u)\psi_{j,h}(s,a)\) with bounded measurable factors, use \(l+2\) in place of \(HSA+2\) on general measurable spaces admitting measurable uniform table errors, conditional laws and measurable all-state optimizers used in the proof. A claim for arbitrary infinite classes without any complexity parameter would fail even on their finite subclasses.

**A calibrated optimizer.** Let the model class at the current history be finite. Conditional on the real model's optimal table, independently draw a model from the posterior given that table. Use this draw as \(Z\). The table is a deterministic function of each of \(M,Z\), and the two are conditionally independent given it. The rate is therefore the entropy of the table, the smallest possible at zero distortion. The target also has the correct posterior marginal. Since \(W\) is independent of both models, \(\Delta_Z=\Delta_M\). Thus the preceding bound applies to the original ratio for this choice of optimizer. The policy sampling law here agrees with ordinary posterior sampling and the information is only about the optimal table. Other exact optimizers can have different marginals, as in §2.

**A lower bound independent of the choice.** Even this existential question cannot have a general answer of order \(H^2\) up to logarithms alone. Let \(S=H=2\), start in \(g\), and pay 0 there and 1 at the absorbing state \(b\) for every action. Choose a uniform hidden arm \(L\) among \(A\ge2\) arms. At \(g\) the probability of going to \(b\) is \(p+\delta\) for action \(L\) and \(p\) for all others, where \(p=1/2\) and \(\delta=1/4\). Final action values specify the reward table. First action values then recover every transition probability to \(b\), including those at \(b\). On this alphabet and with time-homogeneous rows, **all** zero-distortion reproductions coincide with the true model. Their expected loss is \(\delta(1-1/A)\).

For each acting draw compare the trajectory to the reference with all \(g\)-arms having reach \(p\), executing the same fixed policy. Averaging KL to this reference upper-bounds mutual information, since replacing the reference by the trajectory mixture subtracts a nonnegative divergence. The trajectory chain rule charges \(\mathrm{kl}(p+\delta\|p)\) only for choosing the hidden arm in \(g\). The first probability is \(1/A\). For the second transition, even counting the final state, the probability is at most \(1/A\) because the prescribed second action at \(g\) is independent of \(L\) before testing whether \(g\) was reached. Thus
\[
 J\le 2\,\mathrm{kl}(p+\delta\|p)/A,\qquad
 \Delta_Z^2/J\ge A/32.
\]
The last inequality uses \(\mathrm{kl}(3/4\|1/2)\le 1/4\), for instance by the chi-square bound. The first transition already gives positive information.

## 7. Policy tests when the environment is known

Switch to the finite discounted setting of [Grimm et al., Proper Value Equivalence, §§3 and 7](https://arxiv.org/pdf/2106.10316v2#page=4). Fix \(n\ge1\) states, \(m\ge2\) actions per state, \(0<\gamma<1\), and rewards in \([0,1]\). Policies in a test menu are stationary, possibly randomized at each visit. A surrogate \(N\) passes the menu for \(M\) at tolerance \(\eta\) if
\[
 \|V_M^\pi-V_N^\pi\|_\infty\le\eta
 \qquad\text{for every tested }\pi.
\]
The test uses a vector across all starting states. We require that **every** stationary policy optimal in \(N\) from all states has sup-norm loss at most \(\varepsilon\) in \(M\). We first allow the designer to know \(M\), committing to the tests before seeing \(N\). Counting profiles does not count learning \(M\), the bits specifying their probabilities, or samples needed to estimate their values.

**Theorem 5 (sharp number of profiles).** At zero tolerance the worst-case minimum for exact planning is \(m\). With \(\eta>0\) put
\[
 E=(1+\gamma)\eta,\qquad c=4E/(1-\gamma),\qquad
 B=(\gamma c+E)/(1-\gamma),\qquad
 L=\max\left\{c,\frac{2(\eta+\gamma B)}{1-\gamma}\right\}.
\]
Then \(m\) profiles guarantee true loss at most \(L/(1-\gamma)\). Fewer than \(m\) profiles can fail even at zero tolerance by \(1/[10(1-\gamma)]\). Thus the exact worst-case minimum is still \(m\) whenever the requested error lies between the upper guarantee and the strict lower threshold. In particular the upper guarantee is at most \(40\eta/(1-\gamma)^4\).

**Construction.** Take an optimal deterministic baseline \(\pi_0\) with value \(v=V_M^*\). At each state arrange the other \(m-1\) actions in any order. Make one test per column of this arrangement, in addition to the baseline. For a column let \(a_s\) be its action at \(s\), \(P_a\) the row kernel of these actions and \(P_0\) the baseline kernel in \(M\). Write \(T_{s,a}v\) for the one-step reward plus discounted expected continuation there. Put \(g_s=v_s-T_{s,a_s}v\ge0\).

For any \(c>0\) solve the capped equation
\[
 d_s=\min\{c,g_s+\gamma(P_a d)_s\}.
 \tag{5}
\]
The right side is a sup-norm contraction. Its unique solution is in \([0,c]^n\). With rational data and rational \(c\), maximize \(\sum_s d_s\) under \(0\le d\le c\) and \(d\le g+\gamma P_a d\). Every feasible vector lies below its image, so monotone iteration bounds it by the fixed point, which is itself feasible. This gives a polynomial-time construction by ordinary discounted planning and one linear program per column.

Set \(A_s=g_s+\gamma(P_a d)_s\) and \(C_s=\gamma(P_0 d)_s<c\). If \(A_s\le c\), play \(a_s\) with probability \(p_s=1\). Otherwise set
\[
 p_s=\frac{c-C_s}{A_s-C_s}
\]
and play the baseline with probability \(1-p_s\). This makes \(p_s A_s+(1-p_s)C_s=d_s\). Substituting in the policy Bellman equation proves \(V_M^\pi=v-d\). Each \(p_s>0\), \(p_sg_s\le c\), and either \(p_s=1\) or \(d_s=c\). The cap keeps all losses small while letting a rare choice measure a large disadvantage. This also handles ties in the real model.

**Transfer.** Let primes denote the surrogate. Define \(D'_{s,a}=v_s-T'_{s,a}v\). The baseline test gives \(|D'_{s,\pi_0(s)}|\le E\). For a column test,
\[
 \left|p_sD'_{s,a_s}+(1-p_s)D'_{s,\pi_0(s)}
 -(d_s-\gamma(P'_\pi d)_s)\right|\le E .
 \tag{6}
\]
Indeed the surrogate residual at \(v-d\) is bounded by \(1+\gamma\) times its distance to the fixed point \(V_N^\pi\). This argument uses no transition matching. At pure rows, \(D'_{s,a_s}\ge-\gamma c-E\) and \(g_s\le c\). At mixed rows, \(d_s=c\), so for any \(c\) with \((1-\gamma)c\ge4E\),
\[
 p_sD'_{s,a_s}\ge(1-\gamma)c-2E
 \ge(1-\gamma)c/2\ge (1-\gamma)p_s g_s/2.
\]
Consequently **every** action has \(D'_{s,a}\ge-\gamma c-E\). Let \(z=V_N^*-v\). The baseline implies \(z\ge-\eta\). The optimal surrogate equation gives \(\max_s z_s\le\gamma c+E+\gamma\max_s z_s\), hence \(z\le B\). For every surrogate greedy action,
\[
 D'_{s,a}=-z_s+\gamma(P'_{s,a}z)\le\eta+\gamma B .
\]
Thus every such action has true disadvantage at most \(L\). A stochastic optimum is supported on these actions, so summing the true discounted losses gives \(L/(1-\gamma)\). For the coarse bound use \(E\le2\eta,\ c\le8\eta/(1-\gamma)\) and \(B\le10\eta/(1-\gamma)^2\).

For \(\eta=0\) take any positive cap small enough that \(L\) is less than the minimum strictly positive true disadvantage, using \(E=0,\ B=\gamma c/(1-\gamma)\) in the formulas. This fixes one menu for all surrogates. If there are no such disadvantages all policies are optimal. This proves exact sufficiency.

**Necessity.** Consider an environment of self-loops with reward \(3/5\) for one action \(a_0\) at a chosen state and \(1/2\) for all others. With \(k<m\) tests, their \(k\) probability rows at that state have a common nonzero null vector \(f\). Normalize its maximum absolute coordinate to one. For \(k>0\) the minimum is at most zero and the maximum at least zero, so its oscillation is at least one. Orient the sign so some \(i\) has \(f_i-f_{a_0}\ge1/2\). Add \(2f/5\) to the rewards at this state. They remain in \([0,1]\). All tested values agree exactly, and in the surrogate action \(i\) beats \(a_0\) by at least \(1/10\). Thus any surrogate optimum loses \(1/[10(1-\gamma)]\) in truth. Without tests simply exchange the two best actions. If the teacher adapts deterministically to the true values, the surrogate reproduces the entire realized transcript. The same pathwise lower bound applies when the menu must protect against every consistent surrogate after realization. A guarantee in probability against one surrogate fixed before random draws has different quantifiers.

## 8. What if the tests precede knowledge of the model?

**Theorem 6.** A deterministic menu fixed before the model and required to work for every pair \(M,N\) needs all \(m^n\) profiles for exact planning. The same lower bound holds for loss less than \(\gamma^{n-1}/(1-\gamma)\) with exact tests.

The full menu suffices by [Grimm et al., Corollary 1](https://arxiv.org/pdf/2106.10316v2#page=4). Indeed any deterministic optimum in \(N\) must then have the same values as an optimum in \(M\). Any optimal action at any state can be included in a deterministic optimum, so randomizing among those actions also works. More generally the full menu gives loss at most \(2\eta\) by comparing a true optimizer with a surrogate optimizer. For randomized surrogate optima, the worst true value among policies supported on surrogate-optimal actions is attained by a deterministic one, by minimizing the true Bellman operator over those actions.

For necessity take a missing word \(w\) specifying one action at each state of a chain. Its designated actions move from \(s\) to \(s+1\) at zero reward, except that the final designated action stays and pays one per step. Every other action stays and pays zero. In \(N\) erase the designated first action by making it a zero self-loop. A tested policy starting in state one either fails to leave, or eventually fails to collect. Its value is zero in both models. Starts farther down the chain cannot return to state one. Thus every tested value vector matches. A surrogate optimizer can stay forever at the first state at zero reward in \(M\), losing \(\gamma^{n-1}/(1-\gamma)\). To force a strict reversal, pay a small common positive reward per loop for one wrong first action in both models. Those tests taking it still agree, and a designated first action in \(N\) only delays the reward. The loss approaches the displayed quantity. The argument includes \(n=1\), where erasing the designated action erases its reward.

**Theorem 7 (precision barrier).** With \(h+2\) states let \(V=\gamma^h/(1-\gamma)\). For any menu of \(k\) stationary stochastic profiles fixed in advance, some pair of models matches every test within \(Vk/m^h\) and permits a surrogate optimum of loss \(V\).

Use \(h\ge1\) decision states, one absorbing zero state and one absorbing state paying one each step. A designated action at each decision advances along the chain to the paying state. Every wrong move immediately goes to the zero state. Fix a menu \(\mathcal T\). A given word \(w\) is executed from the start by profile \(\pi\) with probability \(\prod_{s=1}^h\pi(w_s\mid s)\). Summing this over words gives one. Hence for some word the sum over the entire menu is at most \(k/m^h\). Use this word for the true chain. In the surrogate break the first edge to the zero state. All downstream values coincide and the difference at state one is at most \(Vk/m^h\). Any wrong first move can be made part of a surrogate optimum. This proves the result.

For \(\varepsilon<V\), uniform protection at tolerance \(\eta\) thus requires \(k>\eta m^h/V\). For example \(\gamma=1-1/h\), \(h\ge2\), and a fixed positive relative tolerance \(\eta/V\) give exponential growth. This is a lower bound against a menu before seeing the model. It does not apply to the adaptive procedure below.

**Exact stochastic tests.** With exact real values there is a different result. For a fixed \(M\), \(mn\) independent profiles drawn from a density on the product of statewise simplexes determine the entire value map almost surely, against every consistent surrogate. The density is with respect to full-dimensional Lebesgue measure in free policy coordinates.

Fix a state \(s\) and use state \(n\) as reference. Define
\[
 f_{M,s}(\pi)=
 \big(\pi(a\mid s)(1,V_M^\pi(1)-V_M^\pi(n),\ldots,V_M^\pi(n-1)-V_M^\pi(n))\big)_{a=1}^m .
\]
For any matching model, subtracting the policy Bellman equations makes its row differences in reward and in the first \(n-1\) discounted transition probabilities orthogonal to \(f_{M,s}(\pi)\). The omitted transition coordinate follows from row sums. If the tested vectors span all such vectors, all true policy values satisfy the surrogate equations, hence agree by uniqueness. The coordinates are rational functions of the policy, with nonvanishing denominator \(\det(I-\gamma P_\pi)\). If the span has dimension \(l\le mn\), some \(l\)-minor is nonzero for some tuple of profiles. Its numerator is a nonzero polynomial in free coordinates, so independent draws from a density make it nonzero almost surely. Intersect over finitely many states.

One can also choose an exact menu working simultaneously for all models. A generic \(k>2n^2m\) suffices. To see this, each model has \(n^2m\) real parameters after removing redundant transition coordinates. For a pair disagreeing on some policy, its set of agreeing policies is semialgebraic of dimension at most \(p-1\), where \(p=n(m-1)\), by the same rational-function argument. The set of such pairs and \(k\) agreeing profiles is semialgebraic and has dimension at most \(2n^2m+k(p-1)\) by the fiber dimension bound. Projection onto menus cannot increase dimension, so the exceptional set is lower-dimensional. Its closure has empty interior and a rational menu exists outside. These exact statements supply no useful lower bound on numerical conditioning.

## 9. Discovery with a value oracle

The following deterministic procedure counts all discovery queries. Each query for a stationary policy returns a vector within sup error \(\xi\) of its true value vector. Keep the last group of profiles as a certificate. Compare the surrogate with the true vectors at tolerance \(\eta\). If fitting to the reported vectors at tolerance \(\zeta\), take \(\eta=\xi+\zeta\). No independence of query errors is needed.

For a deterministic policy \(\sigma\), let \(\sigma^{s,a}\) change just the action at \(s\). Its switch score is
\[
 d_{s,a}=V_M^{\sigma^{s,a}}(s)-V_M^\sigma(s)
   =N_{s,a}\big(T_{s,a}V_M^\sigma-V_M^\sigma(s)\big),\qquad
 1\le N_{s,a}\le(1-\gamma)^{-1}.
\]
Subtract the two Bellman equations. The residual is supported at \(s\), and the multiplier is the diagonal entry at \(s\) of \(\sum_{l\ge0}\gamma^l P_{\sigma^{s,a}}^l\). The rest of the change vector is the same advantage times the corresponding column of this nonnegative matrix. Thus a positive score improves at least one state and harms none. The largest one-state improvement rule has a direct precedent in [Wu and De Loera, §4](https://arxiv.org/pdf/2206.05809v2).

Query the current policy and its \(n(m-1)\) neighbors. If the largest reported switch score exceeds \(\lambda+2\xi\), take that switch and repeat. Otherwise stop. For \(\lambda>0\), each switch increases the sum of true values by more than \(\lambda\), giving at most \(1+\lfloor n/((1-\gamma)\lambda)\rfloor\) groups of queries. For exact evaluations and zero threshold the procedure terminates because it never revisits a deterministic policy. With exact scores, if \(F=\sum_s(V_M^*(s)-V_M^\sigma(s))>0\), the largest switch improves by at least \((1-\gamma)F/n\). Indeed the largest Bellman residual is at least \((1-\gamma)\|V_M^*-V_M^\sigma\|_\infty\) by contraction. This also gives geometric decrease until a specified positive tolerance is reached.

At termination define
\[
 a=\lambda+4\xi,\qquad B_M=\frac{a}{1-\gamma},\qquad
 B_N=\frac{a+2\eta}{1-\gamma}.
\]
Every true switch score is at most \(a\), and every surrogate score is at most \(a+2\eta\). The multiplier formula and Bellman contraction bound the baseline's two optimality gaps by \(B_M,B_N\), respectively. At an action greedy for the surrogate optimum, the surrogate advantage relative to its baseline is at least \(-\gamma B_N\). The surrogate switch score is therefore at least \(-\gamma B_N/(1-\gamma)\). The true score is at least this minus \(2\eta\). Dividing by the true visit multiplier bounds the true advantage below by the same nonpositive number. Summing the resulting discounted losses and adding the baseline error shows that any surrogate optimum has true loss at most
\[
 B_M+\frac{\gamma B_N/(1-\gamma)+2\eta}{1-\gamma}.
\]
In particular an optimal baseline and all its single-state deviations form an exact deterministic certificate. Queries identify a useful menu even with an unknown model. A single rollout and a full value-vector query are different observation protocols.

## 10. Exact minima for particular models

For completeness one can decide instance-specific minimum cardinality when the model, discount and both tolerances are given as real algebraic data. There is a finite formula even for arbitrary prescribed tolerance. For a trial \(k\) existentially quantify \(k\) stochastic profiles and their true value vectors, constrained by the simplex and policy Bellman equations. Demand absence of a witness consisting of the following objects.

1. A stochastic surrogate with bounded rewards and a fitted value vector for each profile satisfying its policy equation and the error inequalities.
2. A deterministic selector \(\rho\) and a surrogate value vector with equality for its chosen actions and weak optimal Bellman inequalities against all actions.
3. True optimal and true \(\rho\)-value vectors, specified by their respective Bellman equations, with a gap strictly exceeding \(\varepsilon\) somewhere.

The witness uses finitely many polynomial constraints and finite disjunctions. A deterministic witness suffices by restricted-action minimization as in §8. Quantifier elimination over real closed fields therefore decides feasibility. Replacing the fixed \(M\) by a universal model quantifier after the menu gives the universal version.

**Universal feasibility.** For at least two actions, some finite menu works for every pair exactly when
\[
 \varepsilon\ge\min\{2\eta,(1-\gamma)^{-1}\}.
\]
At or above the threshold, the full deterministic menu suffices by the two comparisons of §8 or by the reward range. Below it, put \(d=\min\{2(1-\gamma)\eta,1\}\) and use self-loops everywhere. In truth one action pays \(d\) at every state and all others pay zero. The surrogate always pays \(d/2\). Every policy matches within \(\eta\), yet a surrogate optimizer loses \(d/(1-\gamma)\). Thus the criterion and the finite formula together decide the universal minimum, including infinity. With one action the loss is always zero.

**Individual feasibility.** For the instance-specific question with no cardinality bound the following additional test handles all tolerances.

Let \(\mathcal B\) be the surrogates admitting a bad deterministic selector in \(M\). There are finitely many such selectors and each is optimal on a closed subset of the compact model class. Hence \(\mathcal B\) is compact, including when \(\varepsilon=0\), because badness is evaluated in the fixed \(M\). If some member matches every stochastic policy within tolerance, no menu can work. Otherwise for each member there is a policy whose mismatch strictly exceeds tolerance. Those open exclusions cover \(\mathcal B\) and admit a finite subcover. The all-policy condition is itself decidable by the same quantifier elimination. Thus the model-specific minimum, possibly infinity, is computable. This is an existence and decidability statement. The construction in §7 is the efficient one in its stated accuracy regime.

## 11. Interpretation and verification

The exact optimal action-value table fixes the greedy actions. It can discard how often the agent experiences an error. The two reach probabilities in §2 separate those effects. For policy tests the central distinction is whether the designer can arrange informative deviations. A policy that tries many unrelated suboptimal actions at once can have very different losses in different states. The cap in (5) lets the designer compare them using the same scale. The rare-word example explains why such a choice can matter sharply at finite precision.

The [Lean source](lean/Solution.lean) checks the binary entropy support inequality and its finite-mean consequence, the four-action construction’s unique exponential maximum, posterior and information inequalities, the two-state arithmetic, the strict numerical contradiction, the finite trace and divergence estimates, and the main menu constructions and bounds. The finite divergence proof uses a root-distance inequality, which gives \(B_H\sqrt{rJ}\) in place of \(B_H\sqrt{rJ/2}\). The stronger constant in the text uses standard Pinsker. The mapping from trajectory laws to the formulas, the six-point likelihood reduction and full equality cases, trajectory conditioning, the general-label argument, the oracle iteration and the algebraic decision and genericity arguments are given in prose. See the [scope record](review/scope.md) and [prior comparisons](review/literature.md).
