# Learning from one expert action per visit when no candidate is exact

**Yes.** One fresh expert action at each history visited by the learner suffices for a constant-factor approximation in clean online imitation. The learner returns one of its candidate policies. The guarantee allows a stochastic expert outside the class, unknown transitions and arbitrary episode length.

The extension to noisy labels has a different answer if one asks for a constant independent of noise at the usual statistical price. For a known replacement channel the price of a fixed approximation factor can be exponential. We give matching bounds and an estimator that adjusts to the error of the best candidate without knowing it.

## 1. The question and the rate

[Lee, Gil and Kang, §6, third question](https://arxiv.org/pdf/2612.38141v1#page=17) ask for constant-factor approximation from one sampled action per visited history. [Liu, Wei and Zimmert, Theorem 3.4](https://arxiv.org/pdf/2610.30844v2#page=9) obtain a proper agnostic guarantee with the full teacher distribution on learner rollouts. Lee and coauthors establish the realizable sampled-label rate and analyze approximate class and noise knowledge under pointwise domination. We use their [observation model](https://arxiv.org/pdf/2612.38141v1#page=6) without this last assumption.

An episode has \(H\ge1\) actions. All policies share the same initial law and transition kernels, which can depend on the history. A pre-action history contains the states and past actions through the current state. Let \(P_i\) be the joint trajectory law under policy \(i\). Each episode starts afresh. The learner commits to a policy for the episode, runs it, and obtains one auxiliary label per visited pre-action history. Conditional on all earlier training data and the choice of rollout policy, the episode has that policy’s trajectory law. Conditional also on the realized episode, the labels are independent, with laws
\[
 \widetilde r_t=\theta r_t+\eta\nu_t,\qquad
 r_t=\pi_\star(\cdot\mid h_t),\quad \theta=1-\eta>0,\quad 0\le\eta<1.
\]
The labels have no effect on the trajectory. At evaluation the output policy has no access to the expert. The channel \((\eta,\nu)\) is known and \(\nu_t\) may depend on history. Neither the expert nor its probabilities are given. All probabilities below refer to the learner's training randomization and data unless otherwise stated.

The class has \(M\ge2\) known policies. States and actions can be finite or countable, with exact probabilities, sums and sampling available where needed. Write
\[
 D(p,q)=1-\sum_x\sqrt{p_x q_x}=\tfrac12\sum_x(\sqrt{p_x}-\sqrt{q_x})^2,\quad
 D(i,j)=D(P_i,P_j),\qquad e_*=\min_i D(i,\star).
\]
The square root of \(D\) is a metric. For a total reward in \([0,1]\), the shortfall in expected reward is at most \(\sqrt{2D(i,\star)}\). The target here is the squared Hellinger defect \(D\).

In the clean case set \(L=1\), use the direct test of §3 and impose no support condition. In the noisy case assume a known finite \(\kappa\ge1\) such that, at every history and for each candidate with action distribution \(p\),
\[
 \nu_y\le\kappa(p_y+r_y)\quad\text{whenever }p_y+r_y>0,\qquad
 L=\frac{\theta+\eta\kappa}{\theta^2}.
\]
This is [Lee et al., Definition 6](https://arxiv.org/pdf/2612.38141v1#page=12) applied to the true teacher paired with each candidate. It need not hold between two candidates. We study the range \(\kappa\ge1\) and allow the bound to be loose. In particular \(L\theta^2\ge1\).

**Theorem 1 (unknown approximation error).** For \(0<\delta\le1/16\), let \(h=\log(4M/\delta)\), \(u=Lh/n\) and
\[
 \mathcal R_n(e)=\min\left\{1,
 u+ e\max\left(1,\sqrt{\frac{L}{\log(2+e\sqrt{L}/u)}}\right)\right\}.
\]
There are absolute constants \(0<c_*<C_*<\infty\) with the following properties.

* A learner given the class, channel, declared bound and confidence returns a member \(\widehat i_n\) after each episode. With probability at least \(1-\delta\), **simultaneously for all** \(n\ge1\), \(D(\widehat i_n,\star)\le C_*\mathcal R_n(e_*)\). It needs neither an approximation budget nor the final number of episodes.
* Fix \(n,M,\delta\), any allowed channel parameters \(\eta,\kappa\), and \(0\le e\le1\). For every learner there is a finite instance with those parameters, some known noise distribution, and \(e_*\le e\), for which the output has defect at least \(c_*\mathcal R_n(e)\) with probability greater than \(\delta\). Even a learner given the transitions, horizon and error budget, allowed any choice of rollout policy and any output policy, is subject to this lower bound. The lower examples have two actions and Markov policies. The state count and horizon can depend on the parameters.

Consequently the clean answer is \(O(e_*+\log(M/\delta)/n)\). At \(e_*=0\) we recover the large-horizon dependence of [Lee et al., Theorem 11](https://arxiv.org/pdf/2612.38141v1#page=14). Their more precise horizon dependence in the realizable case can be better for short episodes. The lower bound here takes a worst case over horizons.

A convenient equivalent reading is in terms of sampling multiples. For any \(A\ge1\), an oracle bound with statistical term \(O(Au)\) can have approximation factor
\[
 O\!\left(\max\{1,\sqrt{L/\log(2+A)}\}\right).
\]
In fact one learner admits all these bounds. For an inequality uniform over horizons with any fixed absolute coefficient on \(Au\), the order of this approximation factor is necessary. Constants in this converse can depend on that fixed coefficient. Section 9 gives the quantifiers.

### How the proof works

Two policies may run in disjoint regions after a single mistake. We recover the same random prefix from a rollout of either one. The disagreement of independent candidate labels on these prefixes measures how far apart the policies are over whole trajectories. One sampled teacher label at each retained history then suffices to run a signed comparison. The sign reverses on interchanging the candidates, allowing one rollout to train against all alternatives. A clean measure of policy disagreement selects a single candidate.

Under noise, direct inversion of a product of label probabilities can have variance exponential in episode length. We invert an analytic family on a disk where the observed product is bounded, and estimate the value of a clean comparison outside the disk by a polynomial. The amount of extrapolation controls the compromise between approximation and sampling. Conversely, two candidate experts can each be right on almost all contexts, yet rare deviations can cancel many moments of the noisy labels. This gives the matching obstruction.

## 2. Extracting the same prefix in either direction

Fix a challenger \(i\) and a rollout policy \(j\). At each pre-action history \(h\) write
\[
 x_h=P_i(h),\qquad y_h=P_j(h),\qquad c_h=\min\{x_h,y_h\}.
\]
Let \(b_h\) be the sum of \(c\) over the next pre-action histories, with \(b_h=0\) at the final action. At a nonfinal history with candidate action laws \(p,q\), the common transition cancels and
\[
 b_h=\sum_a\min(x_h p_a,y_h q_a)\le c_h.
\]
The endpoint masses \(e_h=c_h-b_h\) sum to one by telescoping, since the initial state has the same law for the two policies. A prefix with this endpoint law includes \(h\) with probability \(c_h\). These are the agreement masses of [Völlering's maximal agreement coupling](https://arxiv.org/pdf/1608.01511#page=4) and [Ernst, Kendall, Roberts and Rosenthal's MEXIT, Theorem 6](https://arxiv.org/pdf/1702.03917v4#page=7), applied to the pre-action histories, with the final action still to be labelled.

**Implementation.** Work backward on the realized rollout from \(j\). If a later endpoint has already been chosen, keep it. Otherwise stop at \(h\) with probability
\[
 \frac{c_h-b_h}{y_h-b_h}.
\]
If the denominator vanishes, this decision is reached with zero probability. Indeed by backward induction the mass passing through \(h\) with a later endpoint is \(b_h\), leaving \(y_h-b_h\). The new endpoint mass is then \(c_h-b_h\). At a root all remaining mass is used. The implementation only needs \(x_h/y_h\), the product of past action probability ratios, and \(b_h/y_h\), obtained from the displayed sum. The rollout has \(y_h>0\) almost surely. No transition kernel needs to be evaluated.

Choose the endpoint independently of labels given the trajectory. Conditional on the past, the two candidates and the endpoint history, labels through the endpoint are independent with the stated historywise laws. Both this law and the endpoint distribution are exactly the same if \(i\) and \(j\) are interchanged. We will reuse the rollout and expert labels for all challengers.

### What is measured on the prefix?

For any policies \(l,m\), let \(d_h\) be the squared Hellinger defect of their two local action distributions, and \(s_h\) the product of their local affinities \(1-d\) along strict ancestors. Put \(D_h(l,m)=1-s_h(1-d_h)\). This is the defect of the two **product laws of auxiliary labels** along this fixed prefix. Expanding the first decrement of a product gives
\[
 \mathbb E_e D_h(l,m)=\sum_h c_h s_h d_h.                                      \tag{1}
\]
The overlap \(c\) still belongs to \(i,j\). We need the two different directions
\[
 D(i,j)\le 6\,\mathbb E_e D_h(i,j),\qquad
 \mathbb E_e D_h(i,l)\le4D(i,l).                                                \tag{2}
\]
The second holds equally with \(j\) in place of \(i\).

For the first, use the harmonic mass \(m_h=2x_hy_h/(x_h+y_h)\) from the proof of [Lee et al., Proposition 5](https://arxiv.org/pdf/2612.38141v1#page=9), zero at a joint zero. For this calculation add the full paths as children at the final action. Index the children by \(a\), including any next-state randomness in this index. The child masses \(X_a,Y_a\) have geometric sum \(\sqrt{x_h y_h}(1-d_h)\) for \(i,j\). Weighted Cauchy–Schwarz gives
\[
 \sum_{\rm child}m_{\rm child}\ge
 \frac{2(\sum_a\sqrt{X_aY_a})^2}{x_h+y_h}
 =m_h(1-d_h)^2.
\]
The zero cases hold directly. Thus the decrease of \(s m\) at the node is at most \(s_h m_h[1-(1-d_h)^3]\le6s_h c_h d_h\). At the roots the total is one. On full paths \(s m\) is bounded by the geometric mass, whose sum is \(1-D(i,j)\). Telescoping proves the first inequality.

For the second, \(c_h\le x_h\). Equation (1) is therefore at most \(\sum_\tau P_i(\tau) f_\tau\), where \(f_\tau=1-\prod_{h\in\tau}(1-d_h)\) now uses \(i,l\). Write \(P=P_i,Q=P_l,G_\tau=\sqrt{P(\tau)Q(\tau)}\). Augment each trajectory with an independent auxiliary label from its own policy at every history. The local affinity is squared. Telescoping the trajectory affinity before and after adding the labels gives
\[
 \begin{aligned}
 1-\sum_\tau G_\tau(1-f_\tau)
  &=\sum_h s_h\sqrt{P(h)Q(h)}[1-(1-d_h)^2]\\
  &\le 2\sum_h\sqrt{P(h)Q(h)}d_h=2D(P,Q).
 \end{aligned}
\]
Hence \(\sum G_\tau f_\tau\le D(P,Q)\). The elementary inequality \(P f\le 2G f+(\sqrt P-\sqrt Q)^2\) for \(0\le f\le1\) finishes (2). The calculation uses no support inclusion. All telescopings are over finitely many depths and nonnegative masses.

## 3. From a comparison test to a policy

All comparisons below are conditional on one selected prefix. Let \(p,q,r\) denote the clean product laws of its label tuple for \(i,j,\star\), respectively, and put \(d=D(p,q)\), \(v=D(p,r)\). These are path-specific quantities. Tildes indicate the observed versions.

**Sufficient test.** Let \(0<\omega\le1,\ K\ge1\) be known and fixed. Suppose an observable score \(Z\) reverses sign in distribution under interchange of the two candidates and satisfies
\[
 |Z|\le K,\qquad \mathbb E_{\widetilde r} Z\ge\omega d-200v,\qquad
 \mathbb E_{\widetilde r} Z^2\le K(d+v).                                      \tag{3}
\]
The expectation includes any auxiliary simulation. Only the teacher's one tuple may be used. It is enough to check (3) separately on each prefix.

In a run of the procedure start with \(W_i=1/M\). At each round draw \(j\) with probability \(W_j/\sum_i W_i\). Roll out \(j\), select a prefix for every \(i\) as in §2, store its **clean** \(X_i=D_h(i,j)\), and update simultaneously by
\[
 W_i\ \longleftarrow\ W_i(1+\lambda Z_{ij}),\qquad \lambda=\omega/(8K).
\]
Scores may be dependent across comparisons. Let \(j_t\) be the rollout indices, \(L_i=\sum_{t\le n}D(i,j_t)\), and \(S_i=\sum_{t\le n}X_{ti}\).

**Lemma 2.** For a fixed nearest candidate \(i_0\), with probability at least \(1-\delta\) the following hold simultaneously at all sample sizes and for all \(i\), with \(b=\log(4M/\delta)\).
\[
 \begin{split}
 L_{i_0}&\le \frac{9648}{\omega}\,n e_*+
           \frac{96K}{\omega^2}\log(16M/\delta^2),\\
 L_i/12-b&\le S_i\le8L_i+b.                                                   \tag{4}
 \end{split}
\]
In particular, any minimizer \(m\) of \(S_i\) obeys
\[
 n D(m,\star)\le196 L_{i_0}+48b+4ne_* .                                     \tag{5}
\]

*Proof.* The weights are positive. Given the past before drawing \(j\), the expected change of the total weight is proportional to \(\sum_{ij}W_i W_j\mathbb E Z_{ij}=0\), because of the symmetric prefix law. Thus the total is a martingale starting at one. Since \(|\lambda Z|\le1/8\), use \(1/(1+x)\le1-x+2x^2\) for \(x\ge-1/2\). Equation (3) implies
\[
 \mathbb E(1+\lambda Z)^{-1}\le1-\lambda\omega d/2+201\lambda v.
\]
Average over the prefixes conditional on the past and \(j\), then use (2) and \(1+x\le e^x\). We get
\[
 \mathbb E[(1+\lambda Z_{ij})^{-1}\mid j,\text{past}]
 \le \exp[-aD(i,j)+b'D(i,\star)],\qquad
 a=\lambda\omega/12,\quad b'=804\lambda .
\]
Consequently \(\exp(aL_{i_0}-b'ne_*)/(M W_{i_0})\) is a nonnegative supermartingale starting at one. By Ville's inequality, except on an event of probability \(\delta/2\), neither this process nor the total weight ever exceeds \(4/\delta\). Multiply the two bounds and use \(W_{i_0}\le\sum_iW_i\). This proves the first line of (4).

For the second line let \(\mu_{ti}\) be the conditional mean of \(X_{ti}\) given the past and \(j_t\). By (2) it lies between \(D(i,j_t)/6\) and \(4D(i,j_t)\). For \(0\le X\le1\) with conditional mean \(\mu\), the secant line bounds for \(\exp(X)\) and \(\exp(-X)\) give conditional means at most one for
\(\exp(X-2\mu)\) and \(\exp(\mu/2-X)\). Their products are supermartingales, since conditioning first on \(j_t\) and then averaging it out preserves the inequality. Apply Ville's inequality with failure probability \(\delta/(4M)\) for each direction and candidate. This proves (4). All uses of the maximal inequality follow alternatively by stopping at the first crossing up to a finite time and then increasing that time.

For a minimizer \(m\), (4) gives \(L_m\le96L_{i_0}+24b\). Twice applying the triangle inequality for \(\sqrt D\) gives
\[
 nD(m,\star)\le2L_m+2\sum_t D(j_t,\star)\le2L_m+4L_{i_0}+4ne_*,
\]
proving (5). \(\square\)

### A short proof in the clean case

The following test alone answers the clean question. Use the bounded contrast from [Baraud and Birgé, Proposition 3](https://arxiv.org/pdf/1605.05051v5#page=12) on the whole tuple,
\[
 u(y)=\frac{\sqrt{p(y)}-\sqrt{q(y)}}{\sqrt{p(y)}+\sqrt{q(y)}} ,
\]
zero on joint zeros. Given the actual label tuple \(Y\), independently choose one of \(p,q\) by a fair coin and sample one synthetic tuple \(Y'\) from that chosen candidate. The score is \(Z=u(Y)-u(Y')\).

We have \(\sum(p-q)u=2d,\ \sum(p+q)u^2\le2d\), and \(|u|\le1\). Expanding \(r-p=2\sqrt p(\sqrt r-\sqrt p)+(\sqrt r-\sqrt p)^2\) and using Cauchy–Schwarz gives
\[
 |\mathbb E_r u-\mathbb E_p u|\le4\sqrt{dv}+2v\le d/2+10v .
\]
Moreover \(\mathbb E_r u^2\le2\mathbb E_p u^2+4v\le4d+4v\), and the synthetic second moment is at most \(d\). Thus (3) holds with \(\omega=1/2,K=16\). The product probabilities only need to be evaluated on two sampled tuples. Lemma 2 proves the clean upper bound, with a single returned candidate and no tuning. The remaining sections address the noisy statistical problem.

## 4. A noisy comparison with a tunable price

Fix a real tuning parameter \(1\le k\le L\). We construct a test satisfying (3) with
\[
 \omega=\frac{1}{2048}\sqrt{k/L},\qquad K\le\exp(C k).                         \tag{6}
\]
Here and below \(C\) denotes a finite absolute constant. We specify admissible test parameters so the scheme does not require unknown distribution-dependent constants. This section treats the conditional mean. Section 5 treats a single realization of the test. The distinction is essential for a uniform bound over horizons.

Write \(p_t,q_t,r_t\) for the three action distributions at a fixed sequence of retained histories. Set
\[
 d_t=D(p_t,q_t),\quad v_t=D(p_t,r_t),\quad
 \alpha_t=\prod_{j<t}(1-d_j),\quad d=\sum_t\alpha_t d_t,\quad
 v=1-\prod_t(1-v_t).
\]
These \(d,v\) equal the clean tuple defects in §3.

### A contrast protected against extraneous noise

Take the square-root contrast of §3 at a single coordinate. Set \(u_t(y)=0\) on joint zeros and also where \(\nu_t(y)>5\kappa(p_t(y)+q_t(y))\). Put
\[
 h_t=\tfrac12\sum_y(p_t(y)-q_t(y))u_t(y),\quad
 h'=\sum_t\alpha_t h_t,\quad
 w_t(y)=\alpha_t\left[u_t(y)-\frac{\mathbb E_{p_t}u_t+\mathbb E_{q_t}u_t}{2}\right].
\]
We have \(0\le h_t\le d_t\) and \(h'\ge d-2v\). Indeed, on any discarded coordinate of positive candidate mass the truth probability is greater than \(4(p_t+q_t)\), by applying domination with a positive candidate. Thus
\((\sqrt{p_t}-\sqrt{q_t})^2\le(\sqrt{p_t}-\sqrt{r_t})^2\)
there. This gives \(h_t\ge d_t-v_t\). For \(v\le1/2\), \(\sum v_t\le-\log(1-v)\le2v\). For \(v>1/2\) use \(h'\ge0\).

Under \(p_t,q_t\) the means of \(w_t\) are \(\alpha_t h_t,-\alpha_t h_t\). We will also use
\[
 \sum_t\mathbb E_{p_t}w_t^2,\ \sum_t\mathbb E_{q_t}w_t^2\le8d,\qquad
 \sum_t\mathbb E_{\nu_t} w_t^2\le24\kappa d .                                  \tag{7}
\]
In fact \(\sum_y(p_t+q_t)u_t^2\le2d_t\) and the mask gives \(\sum_y\nu_t u_t^2\le10\kappa d_t\). Jensen bounds the squared centering constant by \(d_t\). Apply \((x-y)^2\le2x^2+2y^2\) and \(\alpha_t^2\le\alpha_t\).

### An analytic comparison

Let
\[
 c=1/1024,\quad z_0=\min(c/\omega,2/\theta),\quad R=4/\theta,\quad J=R/z_0 .
\]
Then \(z_0\ge2\) and \(2\le J\le2\sqrt k\). For real \(w\) and complex \(z\) in the open right half-plane, define
\[
 g_z(w)=1+\frac{2\mathrm i\omega w}{1-\mathrm i z\omega w},
 \qquad F_s(z)=\prod_t\mathbb E_{s_t}g_z(w_t).
\]
For \(w\ne0\), \(g_z(w)-1=-2/(z+\mathrm i/(\omega w))\). This gives, also at zero,
\[
 \Re(g_z-1)=-\tfrac12(\Re z)|g_z-1|^2,\qquad
 |g_z(w)-g_z(w')|\le 2\omega\frac{|z|^2}{(\Re z)^2}|w-w'|.                    \tag{8}
\]
The second inequality follows by subtracting the fractions and using
\(|1-\mathrm i z a|\ge\Re z/|z|\) for real \(a\). In particular \(|g_z|\le1\) for \(\Re z\ge1\). On compact subsets of the open right half-plane the factors are uniformly bounded, so the expectations are analytic also for countable actions.

At the real point \(z_0\), each mean factor under \(p_t\) differs from \(1+2\mathrm i\omega\mathbb E_{p_t}w_t\) by at most \(2c\omega\mathbb E_{p_t}w_t^2\). The sum of the absolute deviations of the mean factors from one is at most \((2+16c)\omega d\le3\omega d\), both under \(p\) and under \(q\). For complex increments of total absolute size \(x\le1\), the error in replacing their product of one plus each increment by one plus their sum is at most \(e^x-1-x\le x^2\), by expansion. Consequently
\[
 \Im(F_p(z_0)-F_q(z_0))
 \ge4\omega h'-32c\omega d-18\omega^2d
 \ge4\omega h'-\omega d/16 .                                                  \tag{9}
\]

### Extrapolating the comparison

Let \(\mathcal T F\) evaluate the degree \(m=\lceil2J\log(2048J^3)\rceil\) Taylor polynomial of \(F\) about \(R\) at \(z_0\). For functions analytic on a neighborhood of the closed disk of radius \(R-z_0/2\) about \(R\), the coefficient bound from Cauchy's formula yields
\[
 |\mathcal T F-F(z_0)|\le 2J e^{-m/(2J)}\sup_{|z-R|\le R-z_0/2}|F(z)|.
                                                                                \tag{10}
\]
The ratio of radii is \((J-1)/(J-1/2)\). Summing the geometric tail proves the bound. Throughout this larger disk \(\Re z\ge1\) and \(|z|/\Re z\le4J\). Thus \(|\mathcal T F_s|\le2\) for *every* clean product law.

Controlling very close candidates requires an error proportional to their disagreement. To compare \(F_p,F_q\), telescope the products. In a changed factor subtract the value of \(g_z(w_t)\) obtained by setting \(u_t(y)=0\) in that action's input, leaving the centering constant unchanged. This subtracted value is independent of \(y\), so cancels in the difference. By (8) the difference of the products is bounded by
\[
 32\omega J^2\sum_t\alpha_t\sum_y |p_t(y)-q_t(y)|\,|u_t(y)|
 \le64\omega J^2 d.
\]
At \(z_0\) the multiplier \(32J^2\) can be replaced by 2. For \(F_r-F_p\) the same argument replaces the weighted absolute sum by
\[
 B=\sum_t\alpha_t\sum_y|r_t(y)-p_t(y)|\,|u_t(y)|.
\]
For \(v\le1/2\), the square-root expansion of §3 and Cauchy–Schwarz in \(t\) give \(B\le\sum_t\alpha_t(4\sqrt{d_t v_t}+2v_t)\le4\sqrt{2dv}+4v\).

Now \(128J^3e^{-m/(2J)}\le1/16\). Applying (10) to the differences and using (9),
\[
 \Im\mathcal T(F_p-F_q)\ge4\omega h'-\omega d/8,\qquad
 |\mathcal T(F_p-F_q)|\le 5\omega d,\qquad
 |\mathcal T(F_r-F_p)|\le3\omega B .
\]
When \(v\le1/2\), \(3B\le d/2+156v\) by Young's inequality. For \(v>1/2\), simply use \(|\mathcal T(F_r-F_p)|\le4\le8v\). In both regimes
\[
 \Im\mathcal T\big[F_r-(F_p+F_q)/2\big]\ \ge\ \omega d-200v .                 \tag{11}
\]

## 5. Computing one score without an exponential cost in horizon

At each coordinate put
\[
 H_{t,z}(y)=g_z(w_t(y))-1,\qquad
 f_{t,z}(y)=1+\frac{H_{t,z}(y)-\eta\mathbb E_{\nu_t}H_{t,z}}{\theta}.
\]
For the observed tuple \(Y\), set
\[
 U(Y)=\Im\,\mathcal T\left[\prod_t f_{t,\cdot}(Y_t)\right].
\]
The affine correction gives \(\mathbb E_{\widetilde s_t}f_{t,z}=\mathbb E_{s_t}g_z(w_t)\). Independence across labels and the linearity of the Taylor operation give \(\mathbb E_{\widetilde s}U=\Im\mathcal T F_s\). For countable actions, one may pass expectations through the coefficient integrals by the uniform bound below.

Independently flip one fair coin to choose \(\widetilde p\) or \(\widetilde q\) and simulate an entire tuple \(Y'\) from the chosen product. Output \(Z=U(Y)-U(Y')\). Its mean satisfies (11). Interchanging the candidates negates \(w_t\) and conjugates the coefficients, since \(g_z(-w)=\overline{g_{\bar z}(w)}\) and \(R,z_0\) are real. The simulated mixture law is unchanged. This proves sign reversal.

### Why a sample is controlled

For bounding an individual observation we use the **smaller** disk \(|z-R|\le R/2\). There \(2/\theta\le\Re z\le6/\theta\), \(|z|/\Re z\le3\), and \(|H_{t,z}|\le6\omega |w_t|\) directly from the fraction. Write \(a=H_{t,z}/\theta\), \(b=\eta\mathbb E_{\nu_t}H_{t,z}/\theta\). Then
\[
 \begin{aligned}
 |1+a-b|^2
 &\le1+2\Re a-2\Re b+2|a|^2+2|b|^2\\
 &\le1+\left(\frac{\eta\Re z}{\theta}+\frac{2\eta^2}{\theta^2}\right)
                  \mathbb E_{\nu_t}|H_{t,z}|^2 .
 \end{aligned}
\]
Indeed \(2\Re a+2|a|^2\le0\) by (8) at **every observed action**. This sign removes the potentially unbounded accumulation along a long path.

Let \(Q=6912 L\omega^2\). By (7), \(\sum_t\mathbb E_{\nu_t}|H_{t,z}|^2\le864\kappa\omega^2 d\). Every subproduct of the observed factors therefore has squared modulus at most \(\exp(Qd)\). Under either noisy candidate, also
\[
 \sum_t\mathbb E|f_{t,z}-1|^2
 \le \frac{2}{\theta^2}\sum_t\left(\theta\mathbb E_{s_t}|H_{t,z}|^2+
                 (\eta+\eta^2)\mathbb E_{\nu_t}|H_{t,z}|^2\right)
 \le (Q/2)d,\qquad s=p,q.
\]
For independent complex factors the variance, meaning the mean squared modulus of the centered product, is
\(\prod_t\mathbb E|f_{t,z}|^2-\prod_t|\mathbb E f_{t,z}|^2\).
Telescope these products. Every other factor product is bounded by \(\exp(Qd)\) using the corresponding deterministic bounds above, and each changed factor costs at most \(\mathbb E|f_{t,z}-1|^2\). Thus the variance is at most \((Q/2)d\exp(Qd)\).

Cauchy's formula on radius \(R/2\) gives the operator bound \(B_T=2^{m+1}\) on the sup norm of the analytic input, since \(|z_0-R|/(R/2)<2\). It gives the same bound in \(L^2\) for the centered random function, by the triangle inequality for the coefficient integrals. Therefore
\[
 |U|\le B_T e^{Q/2},\qquad
 \max_{s=p,q}\operatorname{Var}_{\widetilde s}U\le B_T^2(Q/2)d e^Q.
\]
The two candidate means differ by at most \(5\omega d\). For \(Y\sim\widetilde p\), independent of the synthetic tuple, this gives \(\mathbb E Z^2\le 2Q B_T^2e^Q d\), by averaging the variance of the difference and the squared difference of means over the coin. The Hellinger defect of the joint observed and synthetic laws under \(r\) and \(p\) is at most \(v\) by data processing for the common replacement channel and the identical synthetic factor. For any two laws \(R',P'\), the pointwise bound \(R'\le2P'+2(\sqrt{R'}-\sqrt{P'})^2\) implies
\[
 \mathbb E_{\widetilde r}Z^2\le B_T^2e^Q(4Qd+16v).
\]
Hence \(K=16B_T^2\exp(2Q)\) suffices in (3). One can use \(K=\exp(64k)\) throughout. Indeed \(m\le40k+1\), since \(J\le2\sqrt k\) and \(2J\log(2048J^3)\le4\sqrt k\log(16384 k^{3/2})\le40k\), and \(Q=27k/16384\).

### Computing the polynomial

Using the variable \(\xi=2(z-R)/R\), the constant term and common geometric ratio of the series for \(H_{t,z}(y)/\theta\) both equal
\[
 \frac{2\mathrm i\omega w_t(y)}{\theta-4\mathrm i\omega w_t(y)} .
\]
Compute the expectation under \(\nu_t\) coefficientwise. Multiply the corrected polynomials, discarding terms of degree greater than \(m\) after each multiplication, and evaluate at \(2(z_0/R-1)\). This uses \(O(MH(|\mathcal A|m+m^2))\) arithmetic operations per update for an explicit finite alphabet \(\mathcal A\), apart from accessing policies. The count is in exact arithmetic. No finite-precision stability guarantee is needed for the statistical result.

**Optional degree reduction.** One can reduce the degree from \(O(J\log(2J))\) to \(O(J)\). Apply the operation to \(G_s(z)=(z_0/z)^2F_s(z)\), and apply the same multiplier to the sample product. Its target at \(z_0\) is unchanged. On the large disk, (8) gives \(|G_s|\le4,\ |G_p-G_q|\le16\omega d,\ |G_r-G_p|\le8\omega B\), because the multiplier cancels \(|z|^2\) in the divided difference. In the unit disk coordinate \((z-R)/(R-z_0/2)\), use twice the Fejér mean of order \(2m'-1\) minus that of order \(m'-1\). Here the order \(j-1\) mean has Taylor multipliers \((1-l/j)_+\) at degree \(l\). It has norm at most one by convolution with the positive normalized Fejér kernel. The combined polynomial has norm at most three and agrees through degree \(m'\). Divide the error by the unit coordinate to power \(m'\) and use the maximum modulus principle. At the target the error is at most \(4e^{-m'/(2J)}\) times the sup norm on the larger disk. Taking \(m'=\lceil2J\log 1024\rceil\) gives the same estimates in (11). On the small disk the multiplier has modulus at most one. All combined Taylor weights lie in \([0,1]\), so \(2^{2m'}\) replaces \(B_T\), still giving \(\exp(O(k))\) cost. The explicit constants in §6 use the unfiltered polynomial.

## 6. One learner for all approximation errors

For a fixed \(k\), (4)–(6) give a bound of order
\(\sqrt{L/k}\,e_*+(L/k)\exp(Ck) h/n\).
We next obtain the stated envelope without choosing the tuning from the unknown \(e_*\). The selection rule uses only candidate probabilities and observed histories.

For \(k=1,\ldots,K_0=\lfloor L\rfloor\), maintain a run of §3 with (6), \(K=\exp(64k)\) and failure budget \(\delta/2^k\). Episode \(t\) goes to run \(\min(K_0,1+v_2(t))\), where \(2^{v_2(t)}\) is the largest power of two dividing \(t\). Only that run uses the episode. Write \(n_k\) for its episode count so far, \(b_k=\log(4M2^k/\delta)\), \(a_k=\sqrt{L/k}\), and \(v_k=\exp(68k)u\). Compute
\[
 U_{ik}=\min\left\{1,\frac{S_{ik}+b_k}{n_k}\right\}\quad\text{if }n_k>0,\qquad U_{ik}=1\quad\text{otherwise},
\]
where \(S_{ik}\) is the sum of the clean prefix defects for \(i\) in that run. No noisy score appears in this selection statistic.

**Selection rule.** Set \(C_0=10^{10}\). Return a minimizer of
\[
 s_i=\max_{1\le k\le K_0}\frac{(U_{ik}/C_0-v_k)_+}{a_k}.
\]
An unused run contributes zero since \(v_k\ge1\) there. Compute the minimum in \(O(M\min\{K_0,1+\lfloor\log_2 n\rfloor\})\) operations after updating the statistics for the active run. Initialize runs as needed. The constants are deliberately loose.

**Proof.** On one event of probability at least \(1-\delta\), (4) holds in every run at every time. On this event, for every \(k,i,n\),
\[
 U_{i_0 k}\le C_0(a_k e_*+v_k),\qquad
 D(i,\star)\le C_0(U_{ik}+a_k e_*+v_k).                                    \tag{12}
\]
To verify this, let \(C_{ik}\) be the average \(D(i,j_t)\) in an active run. By (4),
\[
 C_{ik}\le12U_{ik},\quad U_{ik}\le8C_{ik}+2b_k/n_k,\quad
 C_{i_0 k}\le2\cdot10^7 a_k e_*+10^9 e^{64k} L b_k/n_k.
\]
Also \(D(i,\star)\le2 C_{ik}+4 C_{i_0 k}+4e_*\). When \(n\ge2^{k+1}\), use \(n_k\ge n/2^k-1\ge n/2^{k+1}\), \(b_k\le(1+k)h\) and \(2^{k+1}(1+k)\le e^{4k}\). The cap preserves the bound on \(C_{ik}\) because \(C_{ik}\le1\). For smaller \(n\), \(v_k\ge1\) and \(U_{ik}\le1\), including unused runs. This proves (12).

By (12), \(s_{i_0}\le e_*\), so the chosen \(i\) has \(U_{ik}\le C_0(a_k e_*+v_k)\) for every \(k\). Thus
\[
 D(i,\star)\le C_0(1+C_0)\min_{1\le k\le K_0}(a_k e_*+v_k).
\]
For the analysis alone take \(y=e_*\sqrt L/u\), \(x=\log(2+y)\), and \(k=\min(K_0,\max(1,\lfloor x/136\rfloor))\). Since \(K_0\ge L/2\), \(a_k=O(\max(1,\sqrt{L/x}))\). When \(k=1\), \(v_k=\exp(68)u\). Otherwise \(x\ge272\) and \(v_k\le u\sqrt{2+y}\le2uy/\sqrt x\). Combining these bounds with \(D\le1\) proves the upper bound. The same policy satisfies all the inequalities used to select the tuning in this analysis.

## 7. A lower bound from rare departures from the best policy

We first give the testing reduction and then the pair of mixtures to which it applies. Choose \(d_0=\lfloor\log_2 M\rfloor\ge1\), \(r_0=\log(1/\delta)\), and \(B=d_0\) if \(d_0\ge r_0\), \(B=1\) otherwise. Thus \(h\le4\max(d_0,r_0)\).

With probability \(\lambda_0\in(0,1]\), an episode is active and samples a uniform block from \(B\) blocks, then a uniform context from \(N\) contexts in that block. The block and context are observed and retained. No actions affect transitions. Otherwise the episode is inactive with the same policy for teacher and candidates. Assign each block a sign, independently and uniformly. There is one candidate per sign vector, using the corresponding clean binary action law in each block. If needed, pad to \(M\) with policies differing only at unreachable states and respecting the same domination bound. The two signs within a block have conditional clean trajectory defect at least \(1/3\). Given the signs, draw a teacher parameter **once** independently for each active context from a law depending only on its own block’s sign, then use that fixed table throughout. The context process and inactive branch are common to all sign vectors. The entry differs from the designated candidate with probability at most \(\rho\). For a fresh context, suppose the two sign-dependent mixture laws of the \(H\) labels have defect at most \(b_0\).

**Lemma 3.** Assume
\[
 2\rho\le 1/2048,\qquad \lambda_0 b_0\le1/2,\qquad
 n\lambda_0 b_0\le 10^{-3}h .
\]
With sufficiently large finite \(N\), every learner has some fixed teacher with \(e_*\le2\lambda_0\rho\) for which the probability of error at least \(\lambda_0/256\) exceeds \(\delta\).

*Proof.* Take \(N\ge100n^2/\delta\) and, if \(\rho>0\), \(N\ge100/(\rho^2\delta)\). With probability at least \(1-\delta/100\) the fraction of mismatching entries in the table is at most \(2\rho\), by Chebyshev. This is automatic for \(\rho=0\). Since contexts are observed, the defect is an average of conditional defects. On this event the teacher's distance \(D\) to its designated candidate is at most \(2\lambda_0\rho\).

For the testing calculation, resample each teacher entry on every visit. This changes the joint law of signs and transcript by total variation at most \(\delta/100\). Couple until an active context repeats, an event bounded by \(n(n-1)/(2N)\). In these environments the labels on an episode are conditionally independent draws given the teacher entry and the observed context, regardless of the learner's actions. The learner's entire adaptive transcript and output are a common stochastic transformation of the context and label arrays. We can therefore test by bounding distances between the laws of the arrays alone.

Under resampling, flip one sign. The per-episode defect is at most \(\lambda_0 b_0/B\). By independence the affinity of the \(n\)-episode laws is at least \((1-\lambda_0 b_0/B)^n\). Decode a sign in each block by the nearer candidate to the output's conditional law there, averaging over the uniform contexts. This is a test using only the output policy and the known environment.

* If \(d_0\ge r_0\), total variation per flip is at most \(\sqrt{2n\lambda_0 b_0/d_0}\le0.09\). Pairing the sign vectors shows that the expected fraction of errors exceeds \(0.45\). The probability that this fraction is at least \(0.1\) exceeds \(0.38\).
* If \(d_0< r_0\), use \(\mathrm{TV}\le\sqrt{1-\mathrm{aff}^2}\). With equal prior probabilities the error in the one sign is at least
\[
 \tfrac14 (1-\lambda_0 b_0)^{2n}\ge
 \tfrac14 e^{-4n\lambda_0 b_0}\ge \tfrac14\delta^{0.016}>2\delta.
\]

Return to the fixed-table experiment and intersect with the good-table event. Together these steps lose at most \(0.02\delta\) in probability. A wrong sign in a block forces conditional defect at least \(1/12\) to the designated candidate by the triangle inequality for root Hellinger distance. A tenth wrong gives overall defect at least \(\lambda_0/120\) to the candidate. Hence the defect to the teacher is at least
\(\lambda_0(1/\sqrt{120}-1/\sqrt{2048})^2>\lambda_0/256\).
Averaging gives a fixed sign vector and a good fixed table with failure probability greater than \(\delta\). \(\square\)

## 8. A hard binary channel

Let
\[
 p=\frac{1}{4\kappa},\qquad a=p/2,\qquad
 \nu(1)=1/8,\qquad s=\theta p+\eta/8,\qquad
 W=\frac{s(1-s)}{\theta^2 p}
   =\frac{(1-s)(\theta+\eta\kappa/2)}{\theta^2}.
\]
We have \(3L/8\le W\le L\) since \(s\le1/4\). For \(\eta=0\) take \(\kappa=1\) if none was specified. All clean action probabilities of success will lie in \([p/2,3p/2]\). Thus two such probabilities sum to at least \(p\) and their complements sum to at least \(5/4\), so every teacher satisfies the required domination. Use these same admissible probabilities on inactive or unreachable states.

Whenever \(H\ge4/p\), set \(x=\sqrt{p/H}\le a\). The two candidate actions have probabilities of success \(p\pm x\) at every step of a block. Their one-step defect is at least
\(p-\sqrt{p^2-x^2}\ge x^2/(2p)=1/(2H)\), by keeping the success-coordinate contribution. The product defect is at least \(1-\exp(-1/2)>1/3\).

### Sampling and irreducible error

First give the teacher the exact designated sign in every context. Put \(s_+=s+\theta x\). Since \(s\le s_+\le3/8\), the one-label chi-square divergence of the negative law from the positive law is
\[
 \frac{4\theta^2 x^2}{s_+(1-s_+)}\le\frac4{HW}.
\]
Use \(2D\le\chi^2\) and the product affinity identity to bound the noisy tuple defect by \(2/W\le6/L\). Take \(\lambda_0=\min(1/4,10^{-4}u)\), \(b_0=\min(1,6/L)\), \(\rho=0\). Lemma 3 gives a lower bound of order \(\min(1,u)\).

For \(e>0\) there is also a lower bound of order \(e\) even for improper learners. Choose the two biases continuously between zero separation and the separation above to give clean conditional defect \(e/4\). Use \(N\ge10n\) uniform contexts and independent fair teacher signs at each context, with just two constant-sign candidates and padding. Every table satisfies \(e_*\le e\). Conditional on the observed contexts the signs at unvisited ones remain fair. Decoding as in Lemma 3 gives expected error fraction at least \(0.45\), and thus probability above \(0.38\) of fraction at least \(0.1\). On that event the defect to the actual teacher is at least \(e/160\). Again extract a fixed teacher.

### Matching moments while preserving a dominant candidate

Set \(y=e\sqrt L/u\), let \(l\) be the least odd integer at least \(16\log(2+y)\), and put \(b=1/512\). It suffices to consider \(e>0\) and \(W\ge10^{14}l\). Otherwise either the extra approximation term vanishes or it is at most a universal constant times \(e\). Now take
\[
 H=\lceil 4 b l W/p\rceil,\qquad z=x/a=2/\sqrt{pH},\qquad
 B_0^2=Hp/(4W)\in[bl,2bl].
\]
Then \(z\le1/\sqrt{blW}\), \(lz<0.001\), and \(x\le a\).

Here is an explicit interpolation implementing the heavy-atom construction. Put
\[
 t_j=\cos(j\pi/l),\quad 0\le j\le l,\qquad
 P(s)=\prod_{j=0}^l(s-t_j),\qquad
 \mu_j=\frac{2zP(z)}{(z^2-t_j^2)P'(t_j)}.
\]
The polynomial \(P\) is even, and \(z<1/l\le\sin(\pi/(2l))\le |t_j|\). The weights \(\mu_j\) are the differences of the Lagrange basis polynomials at \(z,-z\). Thus \(\mu=\sum_j\mu_j\delta_{t_j}\) integrates every polynomial of degree at most \(l\) to the difference of its values at these two points. Their signs alternate, because \(\operatorname{sgn} P'(t_j)=(-1)^j\). Testing against the Chebyshev polynomial \(T_l\), with \(T_l(t_j)=(-1)^j\), gives
\[
 \sum_j|\mu_j|=|T_l(z)-T_l(-z)|=2|\sin(l\arcsin z)|\le4lz .
\]
This total absolute mass is minimal among measures representing the difference since \(|T_l|\le1\) on the interval. The positive and negative parts have equal mass \(t_0=|\sin(l\arcsin z)|\), since the difference annihilates constants. Thus
\[
 \Pi_+=\frac{\delta_z+\mu^-}{1+t_0},\qquad
 \Pi_-=\frac{\delta_{-z}+\mu^+}{1+t_0}
\]
are probability measures with matching moments through degree \(l\). They each put mass at least \(1-2lz\) on their designated candidate parameter. The achieved common atom weight \(1/(1+t_0)\) is optimal for the designated points on this interval. Indeed any such pair with common weight at least \(w\) must have \(2w t_0\le2(1-w)\), by comparing its Chebyshev moments. The construction also matches degree \(l+1\) by symmetry. This implements the heavy-atom method of [Carpentier et al., Lemmas A.3–A.4](https://arxiv.org/pdf/1809.08330#page=28) with explicit nodes and a binary observation channel.

In each context draw \(v\) from the appropriate \(\Pi_\pm\), and let the teacher use the fixed probability \(p+av\). Write \(F_+,F_-\) for the resulting two mixtures of noisy label products in a fresh context. We next show
\[
 D(F_-,F_+)\le72l^2z^2\,16^{-l}.                                               \tag{13}
\]
The comparison is [Kania, Wasserman and Balakrishnan, Lemma 10](https://arxiv.org/pdf/2504.13977v3#page=26), written on ordered bits. Under \(Q=\operatorname{Bern}(s_+)^{\otimes H}\), products over subsets of the centered standardized bits form an orthonormal basis. For a mix over \(v\), the density coefficient of a subset of size \(j\) equals
\[
 \left(\frac{\theta a}{\sqrt{s_+(1-s_+)}}\right)^j\mathbb E(v-z)^j .
\]
This follows by independence given \(v\). The coefficients in the difference vanish through degree \(l\). In higher degrees, the difference of the shifted moments is at most
\((2z)^j+4lz(1+z)^j\le6lz(1+z)^j\).
Here the main positive atom is the reference itself. Thus \(F_+\ge Q/2\), and
\[
 \begin{aligned}
 2D(F_-,F_+)&\le\chi^2(F_-\Vert F_+)\\
 &\le 2\,\mathbb E_Q\left[\left(\frac{dF_-}{dQ}-\frac{dF_+}{dQ}\right)^2\right]
 \le72l^2z^2\sum_{j>l}\frac{T^j}{j!},\\
 T&=\frac{H\theta^2a^2(1+z)^2}{s_+(1-s_+)}
       \le(1+z)^2B_0^2\le l/64 .
 \end{aligned}
\]
We used \(\binom Hj\le H^j/j!\). For \(j>l\), \(j!\ge(j/\mathrm e)^j\) makes the tail at most \(2\cdot16^{-l}\), proving (13). Choosing the reference at the main positive atom avoids a loss when the common success probability is very small.

### Completing the minimax lower bound

Use Lemma 3 with
\[
 \rho=2lz,\qquad b_0=\min(1,72l\,16^{-l}/(bW)),\qquad
 \lambda_0=\min(1,10^{-6} e\sqrt{L/l}).
\]
Indeed \(2\rho\le4\sqrt{l/(bW)}\le1/2048\) and \(2\lambda_0\rho\le e\), using \(W\ge3L/8\). Equation (13) verifies the bound by \(b_0\). We have \(\lambda_0 b_0\le1/2\), and
\[
 \frac{n\lambda_0 b_0}{h}\le
 \frac{8}{3}\,\frac{72}{b}\,10^{-6}y\sqrt l\,16^{-l}<10^{-3},
\]
since \(y\le\exp(l/16)\), \(l\ge 11\). We have obtained a lower bound of order
\(\min(1,e\sqrt{L/\log(2+e\sqrt L/u)})\).
For a given set of parameters choose the strongest of the three examples. Their maximum is at least a universal constant times \(\mathcal R_n(e)\). This proves Theorem 1.

## 9. What extra samples buy

The fixed-\(k\) guarantee and the adaptive guarantee each imply the stated approximation versus sampling tradeoff. For the latter split at \(y=e_*\sqrt L/u=A\). If \(y\le A\), the extra term is \(O(Au)\). Otherwise use \(\log(2+y)\ge\log(2+A)\). Thus the *same event* works for every \(A\).

Conversely, suppose an algorithm satisfies \(D\le B e_*+C A u\) uniformly over the instances, where \(A\ge1\) and \(C\) is fixed. Choose \(M=2,\delta=1/16\) and \(n=\lceil D_0 A L h\rceil\), with \(D_0\ge1\) a sufficiently large constant depending only on \(C\) and the lower-bound constant. Then \(1/(2D_0 A)\le u\le1/(D_0 A)\). Put \(l'=\log(2+2D_0 A)\) and \(e=\min(1,\sqrt{l'/L})\). If \(e=1\), the rate in Theorem 1 is one. Otherwise \(e\sqrt L/u\le2D_0 A\sqrt{l'}\), so \(\log(2+e\sqrt L/u)\le2l'\), and the rate is at least \(1/\sqrt2\). Taking \(D_0\) large enough makes \(C A u<c_*/(2\sqrt2)\). The lower bound forces
\[
 B\ge c_*/(2\sqrt2\,e)
 \ \gtrsim_C\ \max\{1,\sqrt{L/\log(2+A)}\}.
\]
In particular a universal approximation factor demands a sampling multiple exponential in \(L\) in the worst case. The upper bound attains an exponential multiple. Neither argument identifies the best exponent constant.

### Interpretation

In the hard example the expert differs from one of two familiar policies only on rare, observable contexts. Which contexts are exceptional is hidden. Within one context the replacement channel obscures small changes in action bias. Repeating a biased coin many times in that episode helps, yet the rare contexts can be chosen so that the first several moments of the observed count agree under the two competing explanations. This is why fitting a slightly wrong class can be much more expensive than identifying a member of a correct class.

The theorem concerns independent labels from a known replacement channel and exact candidate evaluation. It does not give a guarantee for a misspecified channel, a training procedure using labels to steer the same rollout, unbounded policy classes, or optimization of a parameterized network. The exponential cost is worst-case over horizon and available contexts. A fixed short-horizon environment may be easier.

## 10. What changes at a given horizon?

We now fix the number of actions \(H\ge1\), and allow \(\kappa=\infty\), meaning an arbitrary **known** replacement distribution. Set
\[
 t=\frac{\log(4M/\delta)}{n},\qquad
 T=\frac{\theta+\eta\min(\kappa,H)}{\theta^2},\quad
 S=\frac{\eta H}{\theta^2},\quad B=\min(H,\sqrt T),\qquad
 s=\min(1,Lt,t/\theta+\sqrt{St}).
\]
For a noiseless channel put \(T=L=1\) even if \(\kappa=\infty\). For positive noise and no domination put \(L=\infty\). The letter \(B\) in this section denotes an approximation factor, distinct from the number of blocks in Lemma 3.

**Theorem 4 (fixed horizon).** At a prescribed sample size \(n\), there is an estimator returning a single candidate with
\[
 D(\widehat i,\star)\le C(B e_*+s)
\]
with probability at least \(1-\delta\), for an absolute \(C\). No approximation budget is needed. For the same range of \(M,\delta\) as in Theorem 1, the following lower bounds hold even for arbitrary output policies.

* For each \(n\) some realizable instance forces defect at least \(c s\) with probability greater than \(\delta\).
* Suppose a bound \(A e_*+C_1 s\) holds with that confidence for **all** sample sizes and instances at the fixed \(H,\eta,\kappa,M,\delta\). Then \(A\ge c(C_1) B\), with \(c(C_1)>0\).

The realizable statistical term \(s\) is the risk form of [Lee, Gil and Kang, Theorem 11](https://arxiv.org/pdf/2612.38141v1#page=14). Their upper bound deploys an episode mixture. Theorem 4 gives an agnostic approximation bound for a single candidate at that statistical price.

The noise distribution is known in every instance. The lower bounds take the worst case over allowed distributions. The second claim is about the best coefficient at a specified uniform sampling price. It leaves the optimal risk at each fixed triple of horizon, sample size and approximation budget as a separate question.

### A clipped test

Use the prefix, \(p_t,q_t,r_t\), weights \(\alpha_t\), masked contrast \(u_t\) and \(h'\) of §§2–4. With \(\kappa=\infty\), discard only joint zeros. Write \(c_t=(\mathbb E_{\widetilde p_t}u_t+\mathbb E_{\widetilde q_t}u_t)/2\) and form
\[
 A(Y)=\sum_t \alpha_t (u_t(Y_t)-c_t)/\theta,\qquad
 F(Y)=\max(-R,\min(A(Y),R)),\quad R=16\sqrt T.
\]
Take \(Z=F(Y)-F(Y')\), drawing \(Y'\) independently from a fair mixture of the two noisy candidate products. Each run again uses only one real label at each visit. The law of this score reverses sign when the order of the two candidates is reversed.

For any product choosing at each coordinate either candidate's noisy distribution, every subsum has absolute mean at most \(d\), because the means of the terms are \(\pm\alpha_t h_t\). Its variance is at most
\[
 V=\min(10 Ld,\, 2d/\theta+S,\, 10T),
\]
where the first bound is omitted if \(L=\infty\). Indeed, before scaling, either clean endpoint has second moment at most \(2d_t\) for \(u_t\). The replacement second moment is at most \(\min(1,10\kappa d_t)\), by the mask. Use independence, \(\sum\alpha_t^2 d_t\le d\le1\) and \(\sum\alpha_t^2\le H\).

Change the product from \(\widetilde q\) to \(\widetilde p\) one coordinate at a time. Given the other coordinates, subtract the clipped value with \(u_t\) replaced by zero. Each term in the difference in expectations is nonnegative by monotonicity and the sign of \((p_t-q_t)u_t\). Whenever the other centered terms sum to at most \(R-2/\theta\) in absolute value, clipping is inactive and the difference is exactly \(2\alpha_t h_t\). This event has probability at least \(1-10/13^2>1/2\), by Chebyshev and \(\sqrt T\ge1/\theta\). Thus
\[
 \mathbb E_{\widetilde p}F-\mathbb E_{\widetilde q}F\ge h'\ge d-2v.
\]

Changing from \(\widetilde p\) to \(\widetilde r\) instead, the absolute difference is bounded by
\[
 \sum_t\alpha_t\sum_y |p_t(y)-r_t(y)||u_t(y)|\le 2H
\]
because clipping is 1-Lipschitz and the factor \(\theta\) cancels. If \(v\le1/2\), the same sum is at most \(4\sqrt{2dv}+4v\le d/4+36v\), by the proof in §3, Cauchy–Schwarz with weights \(\alpha_t\), and \(\sum v_t\le2v\). For \(v>1/2\) use \(\min(2H,2R)\le64Bv\). It follows that
\[
 \mathbb E_{\widetilde r}Z\ge d/4-65Bv,\qquad
 |Z|\le32\sqrt T,\qquad
 \mathbb E_{\widetilde r}Z^2\le 6(V+d^2)+2048Tv.
\]
For the last claim each endpoint second moment of \(F\) is at most \(V+d^2\). The teacher's is at most \(2(V+d^2)+4R^2v\), by splitting its square-root density into the endpoint density root and a difference and using data processing for the channel.

### Two choices of learning rate

Use the multiplicative update of §3. For \(\lambda\le 1/(4096T)\), \(|\lambda Z|\le1/2\). Apply \(1/(1+x)\le1-x+2x^2\) on that range. For finite \(L\), taking \(\lambda=1/(4096L)\) with \(V\le10Ld\) gives
\[
 \mathbb E_{\widetilde r}(1+\lambda Z)^{-1}
 \le 1-\lambda d/8+67\lambda Bv.
\]
Alternatively take \(\lambda=\min(1,\ T\sqrt{t/S})/(4096T)\), using the first argument if \(S=0\). With \(V\le2d/\theta+S\) the same inequality holds with an extra \(12\lambda^2 S\).

Carry this bound through (2) and the exponential process of Lemma 2. The exponent for the distance to the rollout policy becomes \(\lambda/48\), the cost for approximation becomes \(268\lambda B e_*\) per episode and the second version also pays \(12\lambda^2 S\) per episode. Antisymmetry and the clean medoid argument are unchanged. The resulting bounds are \(O(B e_*+Lt)\) and \(O(B e_*+Tt+\sqrt{St})\), respectively. Use the better statistical bound in advance. If \(St\le1\), then \(Tt\le t/\theta+St\le t/\theta+\sqrt{St}\). Otherwise the second sampling expression is at least one. This proves the claimed upper bound.

### Lower bounds at the prescribed horizon

Use the observed initial state for the block and context in Lemma 3. This needs no extra action. Replace \(1/3\) there by a conditional clean separation \(g>0\). Assume \(2\rho\le g/500\), keeping the two conditions involving \(b_0\). The testing part is unchanged. A tenth wrong forces defect at least \(\lambda_0 g/40\) to the designated candidate. The square-root triangle inequality then gives at least \(\lambda_0 g(1/\sqrt{40}-1/\sqrt{500})^2>\lambda_0 g/100\) to the teacher on a good table. For \(\rho=0\) the first bound suffices.

**Sampling.** Use \(\lambda_0=1,\rho=0\), \(a=10^{-6}s\), \(p=a/(4H)\), candidate probabilities \(p,2p\) of action 1, and replacement probability \(\nu(1)=\min(\kappa p,1/4)\). Domination holds for both actions. The clean product defect is at least
\[
 1-\exp[-Hp(\sqrt2-1)^2/2]\ge c a.
\]
The smaller noisy success probability is \(s_0=\theta p+\eta\min(\kappa p,1/4)\le1/4\). Comparison with its product law by the one-bit chi-square bound and tensorization gives
\[
 b_0\le H\theta^2p^2/s_0
    =\frac{a}{4D_0},\qquad
 D_0=\frac{1}{\theta}+\frac{\eta\min(\kappa,H/a)}{\theta^2}.
\]
Here \(D_0\ge1\), and when \(\kappa\le H/a\), \(D_0=L\) so \(a/D_0\le10^{-6}t\). Otherwise \(D_0=1/\theta+S/a\). If \(t/\theta\) dominates \(\sqrt{St}\) then \(a/D_0\le2\cdot10^{-6} t\). In the opposite case, \(a/D_0\le a^2/S\le4\cdot10^{-12}t\). Hence \(b_0\le1/2\) and \(nb_0\le10^{-3}\log(4M/\delta)\), proving the first claim.

**Approximation.** Put \(p=1/(8H)\), \(\nu(1)=\min(\kappa p,1/8)\) and again use \(p,2p\). The separation is at least
\(g_0=1-\exp[-(\sqrt2-1)^2/16]\).
Fix a sufficiently large \(A_0\ge1\) depending on \(C_1\) and take \(n=\lceil A_0 T\log(4M/\delta)\rceil\). The price satisfies \(s\le1/A_0+1/\sqrt{A_0}\), by using \(L=T\) when \(\kappa\le H\) and \(T=1/\theta+S\) otherwise. Take \(A_0\) so that \(C_1s\le g_0/200\).

Let \(C_2\ge1\) depend only on \(A_0\), and put \(\rho=C_2/B\). First suppose \(\rho\le g_0/1000\). The positive teacher uses \(2p\). The negative teacher chooses \(p\) at each context except with probability \(\rho\), when it uses \(p+p/\rho\). These probabilities are at most \(1/4\) because \(B\le H\), and domination holds throughout. In a fresh context the one-coordinate noisy means agree.

Let \(s_+=2\theta p+\eta\nu(1)\). Then \(p\theta^2 T\le s_+\le1/4\). Against the positive product of bias \(s_+\), the standardized moment difference at degree \(j\ge2\) has magnitude at most
\[
 2\rho\left(\frac{\theta p}{\rho\sqrt{s_+(1-s_+)}}\right)^j .
\]
Indeed the negative teacher's two displacements, in units of \(\theta p\), are \(-1\) and \(1/\rho-1\). The degree-one term vanishes. The same orthogonal expansion as in §8 gives
\[
 2 b_0\le\chi^2\le4\rho^2(\exp(x)-1-x)\le4\rho^2 x^2,\qquad
 x=\frac{H\theta^2 p^2}{\rho^2 s_+(1-s_+)}
 \le\frac{1}{6\rho^2 T}\le\frac{1}{6C_2^2}.
\]
Thus \(b_0\le1/(18 C_2^2 T)\). Choose \(C_2\) so that \((A_0+1)/(18C_2^2)\le10^{-3}\). The testing lemma with \(\lambda_0=1\) forces error at least \(g_0/100\) for some teacher with \(e_*\le2\rho\). This implies \(A\ge g_0 B/(400C_2)\).

In the remaining range \(B<1000C_2/g_0\), a positive absolute lower bound on \(A\) is enough. Use independent fair signs on at least \(10n\) contexts and the same two product policies. As in §8, on an event of probability above \(\delta\), at least one tenth of signs are decoded incorrectly, hence the teacher defect is at least \(g_0/40\). Since \(e_*\le1\), letting \(n\) tend to infinity proves the assertion in this range. \(\square\)
