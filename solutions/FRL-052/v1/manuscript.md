# A cubic horizon bound for offline fitted Q-iteration

**Yes.** Under the population coverage assumption in [FRL-052, revision 1](../../../questions/FRL-052/v1/), ordinary least squares with clipped values achieves the requested leading rate. It uses the same episodes at every step. This addresses the strong-coverage version of the [offline question of Tan, Fan and Wei](https://proceedings.neurips.cc/paper_files/paper/2024/file/d9251dc20346dffe9b6db86dcc6f8cc9-Paper-Conference.pdf#page=10).

## 1. Setting and guarantee

Use $H\ge1$ decisions indexed by $h=0,\ldots,H-1$, terminal value zero and total undiscounted reward. We observe $N$ independent episodes from one fixed initial distribution and one common behavior policy. Write $Z_h=(S_h,A_h)$ and $P_h v(z)=\mathbb E[v(S_{h+1})\mid Z_h=z]$ for the model operator. State-action pairs outside the logging support use the given kernel interpretation. The reward $r_h$ is deterministic in $[0,1]$. We can evaluate a known feature $\phi(z)\in\mathbb R^d$ with $\|\phi(z)\|_2\le1$. Rewards and transition probabilities are linear in this feature, with stage-dependent parameters, allowing signed measures in the representation of $P_h$.

In particular, for every bounded continuation $v$ there is a vector $\theta_h(v)$ with

$$
T_hv(z):=r_h(z)+P_hv(z)=\phi(z)^\top\theta_h(v).
$$

We use this identity and the following condition on the **population** second moment for each stage.

$$
G_h=\mathbb E_b[\phi(Z_h)\phi(Z_h)^\top]\succeq (c/d)I,\qquad c>0.
$$

Here and below the subscript $b$ denotes the logging law. Taking traces gives $c\le1$. Write $m=d/c$. There is no bound on an optimal-to-behavior occupancy ratio. We give the argument for finite state and action sets. The same proof applies with general state spaces and finite actions using measurable features and kernels. For other action sets we require measurable maximizers of the linear scores, including as functions of the fitted coefficients.

Let $B>0$ be a known common upper bound on $V_h^*(s)$ over all stages and states. One can always take $B=H$. Set

$$
D=12dH/\delta,\quad L=\log(DN),\quad t=\sqrt{L/N},\quad M=1024dmH^2,
\qquad 0<\delta<1.
$$

**Theorem.** For $N\ge 2M\log(2MD)$, with probability at least $1-\delta$, simultaneously for every starting state $s$,

$$
V_0^*(s)-V_0^{\widehat\pi}(s)\le16mB\sqrt{HL/N}.
$$

For $B=H$ this gives $16(d/c)\sqrt{H^3L/N}$ and hence the same bound under any initial law. The sample threshold is separate from the leading term. It suffices that $N\ge ML$. Indeed, at $x=2M\log(2MD)$ one has $\log(Dx)\le2\log(2MD)$, and $x-M\log(Dx)$ increases for $x>M$. In particular

$$
32H\sqrt{dm}\,t\le1,\qquad N\ge m,\qquad L\ge1.
$$

## 2. Algorithm

Set $\widehat V_H=0$. Working backwards, write $x_i=\phi(Z_{ih})$ and $Y_i=S_{i,h+1}$, suppressing the stage. Form

$$
\widehat G_h=N^{-1}\sum_i x_ix_i^\top,\qquad
\widehat\theta_h(v)=\widehat G_h^{-1}N^{-1}
                   \sum_i x_i\{r_h(Z_{ih})+v(Y_i)\}.
$$

Return any fixed policy if a matrix is singular. Otherwise use the score $\widehat T_hv(z)=\phi(z)^\top\widehat\theta_h(v)$. Choose $\widehat\pi_h(s)$ to maximize $\widehat T_h\widehat V_{h+1}(s,a)$ with fixed tie breaking. Clip that maximum to $[0,B]$ to obtain $\widehat V_h(s)$. Only observed rewards are used. The algorithm needs neither $c$ nor the behavior policy. In a finite model it uses one linear solve per stage after forming the regression statistics. It can evaluate a maximum at a sampled next state by scanning the actions.

Linearity gives an exact error formula on every nonsingular design, including for continuations chosen after seeing the data. Define

$$
w_i(u)=N^{-1}u^\top\widehat G_h^{-1}x_i,\qquad
E_h(v;u)=\sum_i w_i(u)\big[v(Y_i)-P_hv(Z_{ih})\big].
$$

Since $\sum_i w_i(u)x_i=u$,

$$
\widehat T_h v(z)-T_h v(z)=E_h(v;\phi(z)).
$$

The algebra applies to a random $v$. Centering its summands as random variables requires more care.

## 3. The variance budget uses the logged games

Define $\nu_h=\mathbb E_b[\operatorname{Var}_{P_h}(V^*_{h+1})(Z_h)]$. At a given $z=(s,a)$ put $\mu=P_hV^*_{h+1}(z)$. Nonnegative rewards and optimality give $\mu\le V_h^*(s)\le B$ for every action. Thus

$$
P_h[(B-V^*_{h+1})^2](z)
=\operatorname{Var}_{P_h}(V^*_{h+1})(z)+(B-\mu)^2
\ge\operatorname{Var}_{P_h}(V^*_{h+1})(z)+(B-V_h^*(s))^2.
$$

Average over the behavior pairs and sum over time. The squared distances telescope under the actual law of the recorded states. Cauchy–Schwarz now gives

$$
\sum_h\nu_h\le B^2-\mathbb E_b[(B-V^*_0(S_0))^2]\le B^2,\qquad
\sum_h\sqrt{\nu_h}\le B\sqrt H .
$$

This is the only step where the per-stage marginals have to fit together along a trajectory. In particular, an arbitrary collection of transition samples with unrelated current-state distributions would need a separate variance argument.

## 4. Three simultaneous events

We use scalar Bernstein and Hoeffding inequalities. All directions and nets in the probability calculations are fixed before sampling. A Euclidean ball of radius $R$ has an $\epsilon$-net of size at most $(1+2R/\epsilon)^d$, by packing disjoint balls of radius $\epsilon/2$ around a maximal separated set. The same argument works with centers on the unit sphere. We allocate failure probability $\delta/3$ to each event.

### 4.1 The design

At each stage, whiten $x_i$ by $G_h^{-1/2}$. A fixed unit direction has squared projection in $[0,m]$, mean one and variance at most $m$. Bernstein at deviation $1/4$ bounds failure by $2\exp(-N/(40m))$. Use a $1/4$-net of at most $9^d$ unit directions. For a symmetric matrix the maximum absolute quadratic form on this net is at least half its operator norm, by expanding the difference from a maximizing unit direction. Apply this to the whitened empirical second moment minus identity. With failure probability at most $2H9^d\exp(-N/(40m))\le\delta/3$,

$$
\widehat G_h\succeq G_h/2,\qquad \|\widehat G_h^{-1}\|_{\rm op}\le2m
$$

at all stages. For $\|u\|_2\le1$ this implies

$$
\sum_i w_i(u)^2=u^\top\widehat G_h^{-1}u/N\le2m/N,\qquad
\sum_i |w_i(u)|\le\sqrt{2m}\le2m.
$$

### 4.2 The fixed optimal continuation

At a given stage put $v_*=V^*_{h+1}$ and $\xi_i=v_*(Y_i)-P_hv_*(Z_{ih})$. For coordinate $j$, the variables $x_{ij}\xi_i$ are independent across episodes, centered, bounded in absolute value by $B$, and have variance

$$
v_j=\mathbb E_b[\phi_j(Z_h)^2\operatorname{Var}_{P_h}(v_*)(Z_h)].
$$

Their total variance across coordinates is at most $\nu_h$ because $\|\phi\|_2\le1$. Bernstein and a union bound over $dH$ coordinates give, except with probability $2dH\exp(-L)\le\delta/3$,

$$
\left|N^{-1}\sum_i x_{ij}\xi_i\right|
 \le \sqrt{2v_j}\,t+\tfrac23 B t^2
 \le \tfrac32\sqrt{v_j}\,t+B t^2.
$$

Take the Euclidean norm **before** multiplying by the inverse empirical matrix. The triangle inequality and the design event give, uniformly in $\|u\|_2\le1$,

$$
|E_h(v_*;u)|\le 3m t\sqrt{\nu_h}+2m\sqrt d\, B t^2 .
$$

The leading term uses the sum of the coordinate variances. Bounding each coordinate separately by the same $\nu_h$ would introduce an extra factor of $\sqrt d$.

### 4.3 Reusing the data

On the design event, $\|\widehat\theta_h(\widehat V_{h+1})\|_2\le4mB\le4NB$. Indeed, $r_h(z)\le V_h^*(s)\le B$ and the continuation has been clipped. Taking a maximum over unit features and clipping are jointly 1-Lipschitz from coefficient distance to sup distance of values. Use a deterministic $B/N$-net of the coefficient ball of radius $4NB$ and take the associated clipped maxima. Include the zero function for the terminal stage. One can take the separated set to contain zero from the start. The resulting family $F$ has size at most $(1+8N^2)^d\le(9N^2)^d$.

At stage $h$, condition **only on its $N$ state-action pairs**. The successors are then independent with their respective transition laws. For a fixed $v\in F$, let $R=\|v-v_*\|_\infty$. For a fixed unit direction $u$, the centered difference $E_h(v;u)-E_h(v_*;u)$ is a sum of conditionally independent terms of interval lengths at most $2R|w_i(u)|$. Whenever this stage's design bound holds, Hoeffding gives

$$
|E_h(v;u)-E_h(v_*;u)|\le 5 R\sqrt{dm}\,t
$$

except with conditional probability at most $2\exp(-6dL)$. For $R=0$ it holds identically. Indeed, for $R>0$ the exponent is at least $25dL/4$. There is no conditioning on other stages or on any fitted value.

A $1/2$-net of the unit sphere has size at most $5^d$. A linear form on the unit ball is bounded by twice its maximum absolute value on that net. Taking the union bound over nets and stages costs at most $2H(45N^2)^d\exp(-6dL)\le\delta/3$. More precisely this bounds the probability that some stage has a good design but fails a test, by integrating the stagewise conditional bounds. Thus on the intersection of the three events, every $v\in F$ and every $\|u\|_2\le1$ satisfy

$$
|E_h(v;u)-E_h(v_*;u)|\le\eta\|v-v_*\|_\infty,
\qquad \eta=10\sqrt{dm}\,t,\quad 2H\eta\le1.
$$

Now choose a net point within $\epsilon=B/N$ of $\widehat V_{h+1}$. This choice may depend on all the episodes. The error made in replacing the fitted continuation by that point is at most $2\epsilon\sum_i |w_i(u)|\le4m\epsilon$. Writing $e_{h+1}=\|\widehat V_{h+1}-V^*_{h+1}\|_\infty$ gives

$$
\|\widehat T_h\widehat V_{h+1}-T_h\widehat V_{h+1}\|_\infty
 \le 3mt\sqrt{\nu_h}+b+\eta e_{h+1},
\qquad b=2m\sqrt d\, B t^2+(\eta+4m)B/N.
$$

Since $\eta\le1$, $m,d\ge1$ and $L\ge1$, we have $b\le7m\sqrt d\, B t^2$. In particular $Hb\le mB\sqrt H\, t$ by $32H\sqrt{dm}\,t\le1$.

## 5. From regression to performance

Let $\Delta_h$ denote the left-hand side of the last display, and $U=\sum_h\Delta_h$. Taking maxima and clipping cannot increase the error from an optimal value in $[0,B]$. The true backup is nonexpansive, so $e_h\le\Delta_h+e_{h+1}$. The same argument along the selected greedy action gives

$$
\|\widehat V_h-V_h^{\widehat\pi}\|_\infty
\le\Delta_h+\|\widehat V_{h+1}-V_{h+1}^{\widehat\pi}\|_\infty .
$$

Here the comparison value is also in $[0,B]$, by nonnegativity and optimality. Both terminal errors vanish. Consequently $e_h\le U$ for all $h$, and the loss at time zero is at most $2U$. Summing the regression bounds gives

$$
U\le 3mt\sum_h\sqrt{\nu_h}+Hb+H\eta U.
$$

Absorbing $H\eta U\le U/2$ yields the finer bound $4(3mt\sum_h\sqrt{\nu_h}+Hb)$ on the loss. Substituting the variance and remainder bounds proves the stated $16mB\sqrt H\,t$ guarantee.

## 6. What the result says

For ordinary bounded stage rewards one can use $B=H$. For a goal indicator paid at most once, $B=1$ works if the cap holds from every state and the reward is a deterministic linear function of the current state-action features. The leading term then grows only as $\sqrt H$. The polynomial sample threshold still contains $H^2$. Neither calculation predicts a neural agent's training curve. The theorem needs linear backups, coverage of all feature directions and independent episodes, and controls the policy resulting from a particular offline algorithm.

The [formal file](lean/Solution.lean) treats finite games. It verifies the deterministic implications of the stated regression tests, including the variance budget and policy loss. The sampling inequalities, the construction and sizes of the nets and the probability calculation are mathematical arguments in this paper. See [formal scope](review/scope.md) and [earlier work](review/literature.md).

## 7. When the powers of the horizon are necessary

For comparison, adapt the waiting-state construction of [Zhou, Gu and Szepesvári, Appendix E.1](https://proceedings.mlr.press/v134/zhou21a/zhou21a.pdf#page=39) to a fixed logging policy. This argument also permits a change of reward schedule on the same dynamics. It is a mathematical supplement outside the formal file.

Let $H\ge2$, $d=k+2$ with $k\ge1$, $N\ge1$, and fix weights $b_0,\ldots,b_{H-1}\in[0,1]$. Write

$$
W=\sum_{t=0}^{H-1} t b_t,\qquad
p=\frac1{2H},\qquad
\Delta=\min\left\{\frac1{4kH},\frac1{16\sqrt{HN}}\right\}.
$$

**Proposition.** For every offline learner there is an instance with population coverage $c=1/8$ on which, with probability at least $1/16$, its loss under the initial law is at least $k\Delta W/32$. The probability includes any randomness used to choose the output policy. The policy may use memory and fresh randomness during evaluation.

### Two states

Start uniformly in a waiting state $w$ or an absorbing good state $g$. The reward at time $t$ is $b_t$ in $g$ and zero in $w$. Each stage has a hidden vector $\sigma_h\in\{-1,1\}^k$. From $w$, action $a\in\{-1,1\}^k$ goes to $g$ with probability

$$
q_h(a)=p+\Delta\langle a,\sigma_h\rangle\in[1/(4H),3/(4H)]
$$

and otherwise stays in $w$. Use the unit features
$\phi(w,a)=(1/\sqrt2,a/\sqrt{2k},0)$ and $\phi(g,a)=e_d$.
The reward parameter is $b_he_d$. The transition measures, with $\delta_x$ denoting unit mass at $x$, are

$$
\sqrt2[(1-p)\delta_w+p\delta_g],\qquad
\sqrt{2k}\Delta\sigma_{hj}(\delta_g-\delta_w)\quad(1\le j\le k),\qquad
\delta_g.
$$

Their total masses have Euclidean norm $\sqrt3\le\sqrt d$. Even applied to any function bounded by one in absolute value, the squared norm is at most three. Indeed $k^2\Delta^2\le p(1-p)$, so the squared first coordinate plus the sum over the middle block is bounded by twice the second moment of the function under $(1-p,p)$.

Log independent uniform actions. The probability of waiting at stage $h$ is $\rho_h=(1-p)^h/2\ge1/4$. The feature second moment is diagonal with entries $\rho_h/2$, $\rho_h/(2k)$ repeated $k$ times, and $1-\rho_h$. Every entry is at least $1/(8d)$. The learner may know the construction, the logging rule and the entire reward schedule.

### One bit at a time

Use independent uniform hidden signs as a proof device. Fix every sign except one at $(h,j)$. The two laws of the logged data differ in their conditional kernels only at stage $h$ in $w$. The chain rule and the Bernoulli divergence bound by chi-square give

$$
{\rm KL}(P_+\Vert P_-)\le
N\sup_{a}\frac{4\Delta^2}{q_-(a)(1-q_-(a))}
\le32NH\Delta^2\le1/8 .
$$

Here $q_-$ uses the negative sign at the chosen bit, and $1-q_-\ge1/2$. Pinsker's inequality gives total variation at most $1/4$. Thus any guess based on the data, even with independent randomization, has average error at least $3/8$ on that bit.

For a returned policy, simulate the path that starts in $w$ and always stays there, feeding back zero rewards. Write $a_h^w$ for its action at $h$ and $e_h$ for the number of coordinates of this action that disagree with $\sigma_h$. This simulation needs no knowledge of the signs. Consequently $\mathbb E e_h\ge3k/8$ under the prior, the data and the policy randomization. This step avoids treating an action after a random survival event as an unconditional guess.

### Converting errors into value loss

The optimal action at $w$ can be taken to be $\sigma_h$. By backward induction the difference between the two optimal successor values is

$$
V^*_{h+1}(g)-V^*_{h+1}(w)
=\sum_{t=h+1}^{H-1} b_t(1-p-k\Delta)^{t-h-1}.
$$

The one-step loss against the optimal continuation at $w$ is this gap times $2\Delta e_h$. Couple the simulation to actual deployment with the same policy coins. Given those coins, the returned policy and the signs, the probability of the waiting prefix through $h$ is $\frac12\prod_{i<h}(1-q_i(a_i^w))$. All other prefixes have zero loss at $h$. For each $t>h$, the product of the survival factors before $h$ and after $h$ in the gap is between $(1-3/(4H))^{t-1}\ge1/4$ and one.

Telescoping the optimal value along the deployed trajectory now gives, for the loss $R$ of the returned policy,

$$
\frac{\Delta}{4}\sum_h\sum_{t>h} b_t\,\mathbb E_{\rm coins} e_h
\le R\le k\Delta W .
$$

The inner expectation here integrates only fresh policy coins. Averaging also over signs, data and the learner gives $\mathbb E R\ge3k\Delta W/32$. If $W>0$, the random variable $R/(k\Delta W)$ is in $[0,1]$. Its mean is at most $1/32$ plus the probability it reaches $1/32$. Some fixed sign table therefore gives the claimed probability. For $W=0$ the inequality is automatic.

### Two readings of the same experiment

- Paying one in $g$ at every step gives $W=H(H-1)/2$. The lower bound has order $\min\{H,kH^{3/2}/\sqrt N\}$.
- Paying one in $g$ only at the last decision gives $W=H-1$ and $B=1$. The lower bound has order $\min\{1,k\sqrt{H/N}\}$.

These match the two leading rates above up to logarithms at fixed coverage and confidence, in the range above the upper bound's sample threshold. They do not show that the threshold is necessary. The construction uses $2^k$ actions. It says nothing about the sharp dimension dependence with a fixed small action set.
