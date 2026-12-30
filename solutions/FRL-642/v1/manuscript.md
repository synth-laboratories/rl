# Learning the optimal advantage of a diffusion from whole episodes

## 1. An action held for one interval

A controller watches a nonlinear diffusion on a regular grid. It can change the action only at a grid point. How can it learn from whole episodes without fitting the drift or volatility? And how much does waiting to act cost, even for a controller that knows the law?

We give two answers to the question, depending on **which function has low complexity**. Merely bounding the number of smooth parameters in the data of the problem is insufficient. A bound on the optimal instantaneous advantage, also called the optimal little-$q$ function, can suffice. We use this advantage only together with one number, the optimal return from the start. We do not need a class containing the entire value function or the values of other policies.

Here is the main result at physical horizon one. The full bounds below retain the physical horizon $T$. Write $\Delta=1/M$ for the observation spacing at horizon one, and take $N$ independent episodes with the learner retaining data between them. Regret compares the values of the executed controls with the unrestricted continuous-time optimum. All learning and decisions use grid data. The time between decisions can be a multiple of the observation spacing.

**Theorem 1 (uniform grid).** Suppose the bounded normalized advantages in a known class have a linear representation of dimension $d$ and the true optimal advantage belongs to it. Under the first-order assumptions of Section 2, a model-free procedure has, with high probability,
$$
 \mathrm{Reg}\ \le\ \widetilde O\left(d\sqrt N+\sqrt d\,N\Delta\right).
 \tag{1}
$$
It can use the true total return at the end of each episode, with no intervening reward feedback. Alternatively it can use sampled running rewards and the terminal reward. In both cases its number of changes of candidate across episodes is $O(d\log(2N))$ for fixed class bounds. This counts updates of the learned rule. The rule can choose a different control at every observation.

Under the higher-order condition of Section 4 on **one** function under held actions, the minimax expected order on the resulting class is, up to logarithms,
$$
 \min\{N,\ d\sqrt N+N\Delta\}.
 \tag{2}
$$
More precisely the upper bound is uniform for the specified norm and regularity bounds. For absolute choices of those bounds there are matching lower examples, already in two state dimensions for all $d$ above an absolute constant. The upper bound also holds with high probability. A version with an additional observation at one random time per episode needs only first-order regularity. That version is separate from the grid result.

There is also a matching lower bound for (1) under either feedback convention. In fact, fix an integer $k\ge1$ and impose the weak approximation (11) just at order $k$, together with (4). At $T=1$ the minimax expected order with grid samples, up to logarithms, is
$$
 \min\{N,\ d\sqrt N+N\Delta+\sqrt d\,N\Delta^k\}.
 \tag{2a}
$$
The order-$k$ condition at $k=1$ follows from (4). The last term reflects a statistical ambiguity of the grid experiment. Even if the learner observed the full state and could query every action's reward at each grid time, action effects within each interval could go undetected. A change of Brownian clock makes this possible even with zero running reward and an exact terminal payoff. At first order this last construction permits time Lipschitz constants of the volatility and the tail correction in the drift to grow with the grid frequency. The weak bounds in (4) stay fixed. With sampled rewards a separate example also keeps time Lipschitz constants fixed.

**Theorem 2 (an obstruction).** If instead one assumes only a bounded smooth parametric description of the coefficients and payoffs, there are scalar-state examples with $d$ action coordinates and $d$ unknown parameters, fixed known terminal payoff and no running payoff, on which even continuous observations allow order $N$ regret through exponentially many episodes in $d$. The ellipticity and Lipschitz constants can be fixed. Thus no uniform bound of the form in the question with fixed $\alpha<1$, $\beta>0$ and a polynomial dimension factor follows from such a parameter count.

The upper procedure is statistical. It requires optimization over a **known** normalized function class subject to finitely many linear inequalities. Normalization need not describe a convex set. We give a finite version as well. We make no general polynomial runtime claim.

Sections 2–4 prove the upper bounds. Section 5 gives further forms of the argument, including a kernel version. Sections 6 and 7 give lower bounds. Section 8 compares to prior work.

## 2. What one trajectory can test

Use the controlled Itô equation in the question with a fixed known start $x_0$, compact action set $A$, bounded continuous running reward $r$ and terminal reward $h$, both bounded by one in absolute value. The actual drift $b$ and volatility $\sigma$ may depend on time, state and action. Assume well-posed dynamics under held actions, and the usual Itô formula for the value below. Bounded smooth state-Lipschitz coefficients with uniformly elliptic covariance are the main setting. We write
$$
 D_a f=\partial_t f+b(t,x,a)\cdot\nabla f+
 \tfrac12\operatorname{tr}(\sigma\sigma^\top(t,x,a)\nabla^2 f).
$$
When $f$ has an action argument, all derivatives here keep the action fixed. Let $V$ be a classical optimal value with $V(T,\cdot)=h$ and put
$$
 q_*(t,x,a)=r(t,x,a)+D_a V(t,x),\qquad v_*=V(0,x_0).
$$
Use the reward convention. Thus $\max_a q_*(t,x,a)=0$. Assume the stochastic integral of the value gradient is a true martingale, for example by boundedness of the gradient and diffusion coefficient. Itô's formula for any executed policy gives
$$
 \mathbb E_\pi\left[h(X_T)+\int_0^T r(s,X_s,u_s)\,ds\right]
 =v_*+\mathbb E_\pi\int_0^T q_*(s,X_s,u_s)\,ds .
 \tag{3}
$$
This is the undiscounted, unregularized martingale identity behind [Jia and Zhou's continuous-time q-learning](https://arxiv.org/pdf/2207.00713v1#page=12). One could start with (3) and normalization directly. We use the identity for expectations conditional on history **before** an episode. In particular we do not regress a realized return on the same trajectory's features under an assumption of conditionally centered noise given those features.

### The known class

Use known continuous features $\varphi(t,x,a)\in\mathbb R^d$, $\|\varphi\|\le1$ in Euclidean norm. A candidate $\theta=(v,w)$ predicts $v$ at the start and
$$
 q_w(t,x,a)=w^\top\varphi(t,x,a).
$$
The candidate set $\Theta$ is a known compact set of radius at most $R\ge1$ around zero. It contains $\theta_*=(v_*,w_*)$ with $q_{w_*}=q_*$. Assume for every candidate $|v|\le 1+T$, $|q_w|\le Q$ with $Q\ge1$, and $\max_a q_w(t,x,a)=0$ at every state and time. Take a measurable maximizing action whenever one is needed. If necessary the class can impose further restrictions. A common known upper bound on the radius suffices.

Our first-order assumption is that for all candidates and the running reward, for all starts $(t,x)$ and all fixed actions $a$,
$$
 \left|\mathbb E_{t,x}^a f(t+s,X_{t+s},a)-f(t,x,a)\right|\le Ls
 \quad (0\le s\le T-t),
 \tag{4}
$$
where the superscript denotes holding that action and $f$ is $q_w$ or $r$. Bounded $D_a f$ and a valid expected Itô formula suffice. For instance, known uniform bounds on the relevant derivatives and coefficients suffice. The algorithm never evaluates $D_a$. No lower density, coverage or invertibility condition on the feature covariance appears. For exact returns the assumption on $r$ in (4) is unnecessary.

### A signed quadrature on the observation grid

Let $\Delta=T/M$. Partition the grid into groups of consecutive intervals. At a group's start select a maximizing action for the current candidate and hold it throughout. The action is predictable at that start. Denote the maximum group duration by $H$. A group of duration $h_g$ uses a deterministic weighted sum of function values at grid points of that group, with weights summing to $h_g$ and sum of absolute weights at most $2h_g$. Write $\mathcal Q$ for the sum over groups, evaluating each function at the observed time, state and held action. Shared endpoints use the appropriate action for each group. In the sampled-reward experiment we specify below how to use only left endpoints so even at a boundary only the reward for the newly selected action is needed.

One episode returns a vector $Z$ and a scalar $Y$:
$$
 Z=(1,\mathcal Q\varphi),\qquad
 Y=\begin{cases}
 h(X_T)+\int_0^T r\,dt &\text{exact total},\\
 h(X_T)+\mathcal Q r &\text{sampled rewards}.
 \end{cases}
$$
Thus $\|Z\|\le F=1+2T$ and $|Y|\le F$. A valid test uses the residual $Z^\top\theta-Y$. Its absolute value is at most $U=2+3T+2TQ$ for all candidates. For $f=q_*$ in the first experiment and $f=q_*-r$ in the second, (3) gives
$$
 \mathbb E_\pi[Z^\top\theta_*-Y]
 =\mathbb E_\pi\left[\mathcal Q f-\int_0^T f\,dt\right].
 \tag{5}
$$
Let $\epsilon$ bound the absolute value of this expected difference for any actions chosen at group starts. In particular, for one grid interval per group and its left endpoint alone, (4) yields $\epsilon=LT\Delta$ in both experiments.

For any candidate with $v\ge v_*$, under its own greedy group policy,
$$
 v_*-V^\pi(0,x_0)\le \mathbb E_\pi[Z^\top\theta-Y]+\eta,\qquad
 \eta=5LTH .
 \tag{6}
$$
Indeed the candidate's own advantage vanishes at each group start. Conditional on that start, (4) and the absolute weight bound control the magnitude of its expected quadrature contribution by $2Lh_g^2$. For sampled rewards the expected return approximation costs at most another $3Lh_g^2$ by subtracting the reward at the group start in both terms. Sum over groups. Notice the asymmetry. We want a high-order test of **the true candidate** in (5). For (6) we only need a low-order control estimate for the candidate we try.

## 3. An optimistic test on whole episodes

We give the statistical argument with all dimensions and thresholds. For fixed $0<\delta<1$, set
$$
 \begin{aligned}
 D&=d+1,\qquad C=U\sqrt{8\log(4N^2/\delta)},\\
 K&=1+\left\lceil D\log_2(1+R^2 F^2 N)\right\rceil,\qquad
 \lambda_m=C\sqrt m+\epsilon m .
 \end{aligned}
 \tag{7}
$$
A block is a sequence of complete episodes using the same candidate and group policy. Blocks and the time groups within each episode play different roles.

* Start with all of $\Theta$. At each new block choose a remaining candidate $\theta$ maximizing $v$.
* In each episode execute its policy and record $(Z,Y)$. Within a block let $z_m$ and $y_m$ be the sums of these observations after $m$ episodes.
* End the block as soon as
$$
 z_m^\top\theta-y_m>(1+4\sqrt K)\lambda_m.
 \tag{8}
$$
  Retain only candidates $\theta'$ satisfying $|z_m^\top\theta'-y_m|\le\lambda_m$, then start a new block if episodes remain. Keep all earlier constraints. If there is no crossing, continue until the horizon. Define an arbitrary fallback policy if the candidate set becomes empty.

The computation is on recorded features and scalars. In particular the learner is never asked to compute a diffusion transition, a gradient of an unknown value function, or even the expected feature vector of a policy. The tests can be implemented by retaining the completed block sums and one running sum. If exact optimization is assumed, use measurable choices throughout.

**Confidence.** Consider the residual sequence for $\theta_*$ and that for the candidate in use at the start of each episode. For both sequences subtract the conditional mean before the episode. The resulting martingale differences are bounded by $2U$. By the bounded-difference inequality and a union bound over the two sequences and all deterministic episode intervals, with probability at least $1-\delta$ the absolute centered sum over each interval of length $m$ is at most $C\sqrt m$. This event also controls all data-dependent blocks and their prefixes. It does not union bound over the class of functions. From (5) the true candidate survives every update on this event, so each selected $v$ is optimistic and (6) holds.

**How many crossings can there be?** Index the completed crossings by $i$, and write $X_i=R z_{m_i}/\lambda_{m_i}$, $b_i=(\theta_i-\theta_*)/R$. Each $b_i$ has norm at most two and
$$
 |X_j^\top b_i|\le 2\quad(j<i),\qquad
 X_i^\top b_i>4\sqrt K.
 \tag{9}
$$
Define $A_i=I+\sum_{j<i}X_jX_j^\top$. For $i\le K$,
$$
 b_i^\top A_i b_i\le4i,\qquad X_i^\top A_i^{-1}X_i>4
$$
by Cauchy–Schwarz. Each such crossing multiplies the determinant by more than five. Yet $\sum_i\|X_i\|^2\le R^2 F^2\sum_i m_i\le R^2 F^2 N$ because $C\ge1$. All eigenvalues of every $A_i$ are at most $1+R^2 F^2 N$. This contradicts $K$ crossings. Hence there are at most $K$ blocks, including the last. The geometry is the familiar determinant argument for linear independence at a resolution. Here the vectors come from **realized** whole blocks. They need not concentrate along every possible parameter.

**Regret.** For a block of length $m$, the realized sum of its chosen residuals through the penultimate episode is bounded above by $(1+4\sqrt K)\lambda_{m-1}$, with $\lambda_0=0$. The last term is at most $U$. By (6) and the confidence event, the sum of conditional value gaps over this block is at most
$$
 \eta m+(1+4\sqrt K)\lambda_m+U+C\sqrt m.
$$
Summing and using $\sum_i\sqrt{m_i}\le\sqrt{KN}$ gives
$$
 \mathrm{Reg}\le
 \eta N+5\sqrt K\,\epsilon N+6 C K\sqrt N+K U .
 \tag{10}
$$
This is a high-probability bound on the sum of policy value differences in the question, conditional on the earlier episodes when the policies are chosen. The expectation is bounded by the same expression plus $2(1+T)N\delta$. Use $\delta=(2N)^{-2}$ for an expected guarantee. Every policy also satisfies the trivial bound $2(1+T)N$. This proves (1), with logarithmic dependence on $R$ and explicit physical horizon and regularity constants. It also gives the update count for fixed $R,T$.

The algorithm uses optimism and elimination as in low-rank reinforcement learning. The choice of a whole-episode test uses the normalization of the advantage. No conditional moment identity at an individual state needs to be learned from repeated visits to that state.

## 4. Keeping the dimension out of the mesh term

The bias allowance in (10) is multiplied by $\sqrt K$. A high-order rule applied to the observations within each hold can remove that factor up to logarithms. We use a **longer hold** to obtain the quadrature nodes. We never request values between two points of the specified grid.

Suppose the function $f$ in (5) has the following weak Taylor property. For every integer $j\ge1$ and each fixed start and action there is a polynomial $p$ of degree less than $j$ such that
$$
 \left|\mathbb E_{t,x}^a f(t+s,X_{t+s},a)-p(s)\right|
 \le A_0(A_1 j^\nu s)^j,\qquad 0\le s\le T-t,
 \tag{11}
$$
with fixed $A_0,A_1\ge1$ and $\nu\ge0$. These constants and (4) are regularity bounds with respect to the actual law. Polynomial coefficients in (11) may be completely unknown. For example, iterated Itô integration with $\|D_a^j f\|_\infty\le A_0 A_1^j(j!)^{1+\nu}$ suffices, assuming the formulas are integrable. Indeed the remainder is bounded by $s^j\|D_a^j f\|_\infty/j!$, using the time coordinate in $D_a$. Only the order used below is needed for a fixed problem size.

### A grid rule with controlled weights

For $m\ge8j^3$, take the $m$ left endpoints $i/m$, $0\le i<m$, on the unit interval. There are weights with sum one and total absolute sum at most two integrating all polynomials of degree less than $j$ exactly. To see this, expand $p((1+\cos t)/2)$ as a cosine polynomial. Each coefficient has absolute value at most $2\|p\|_\infty$ by orthogonality. The derivative of the basis function $\cos(k\arccos(2x-1))$ is bounded by $2k^2$ using $|\sin(kt)|\le k|\sin t|$, including the endpoint limits. Thus $\|p'\|_\infty\le4j^3\|p\|_\infty$. A left endpoint is within $1/m$ of a maximizer of $|p|$, so $\|p\|_\infty\le2\max_i|p(i/m)|$. The integral is then a functional of norm at most two on the subspace of these evaluation vectors in the sup norm. Extend it to the whole finite-dimensional space with the same bound. The desired weights are its coordinates. Equivalently solve a linear program minimizing the sum of absolute weights subject to the $j$ monomial equalities. The constant equality gives the weight sum. Rescaling proves the rule on each group.

Take $j=\max(1,\lceil\log_2(2\sqrt K)\rceil)$ and $m_0=8j^3$. If $M\ge m_0$, divide the grid into groups of $m_0$ steps, appending the remainder to the last group. Thus $H\le 2m_0\Delta$. From (11), conditional expectation at a group start, polynomial exactness and the bound on absolute weights give
$$
 \epsilon\le 3T A_0 (A_1 j^\nu H)^j .
 \tag{12}
$$
Here one may use the right side as the bias allowance. If $A_1 j^\nu H\le1/2$, then $\sqrt K\,\epsilon\le 3T A_0 A_1 j^\nu H$ since $2^j\ge2\sqrt K$. Thus the two linear-in-$N$ terms in (10) cost at most
$$
 C'\, T(L+A_0 A_1) j^{3+\nu}N\Delta
$$
for an absolute $C'$. Otherwise $j^{3+\nu}\Delta>1/(32A_1)$ and the trivial bound suffices with a corresponding constant. If $M<m_0$, then $j^3\Delta>T/8$ and one can use the trivial bound as well. At $T=1$ this proves the upper assertion of (2). All logarithms hidden there arise from the thresholds and the order of the rule. The statistical update count does not grow polynomially in $M$.

The higher-order assumption concerns the mean of $f$ while **one** action is held. It is unnecessary for the exponent one at fixed dimension in (1). For (2a), use the same construction with $j=k$ fixed, $m_0=8k^3$ and (12) regardless of whether $A_1 k^\nu H$ is small. This costs $O_k(N\Delta+\sqrt K\,N\Delta^k)$ for the two bias terms at horizon one, with fixed regularity constants. If $M<m_0$ the trivial bound is $O_k(N\Delta)$.

### One extra sensor reading

As a comparison, if a single additional observation is allowed, draw $U_0$ uniformly on $[0,T]$ independently of the path. Do not change the action at this time and do not let the policy depend on the draw. Use $\mathcal Q f=T f(U_0,X_{U_0},u_{U_0})$ and take $Y$ to be the exact return or $h(X_T)+T r(U_0,X_{U_0},u_{U_0})$. Conditional averaging over this extra time makes (5) zero. The same bounds on $Z,Y$ hold, and (6) follows in expectation from (4) for the candidate on ordinary one-step holds. Thus (10) gives (2) as an upper bound without (11) under this enhanced observation model. The regular-grid argument does not use this enhancement.

## 5. Computation, approximation and kernels

**Finite alternative.** For a specified finite dictionary $\Theta$ the selection step just filters the list and compares the remaining start values. If only a compact parameterization is available and a finite radius-$\rho$ net inside $\Theta$ can be generated, run on the net. The closest point to $\theta_*$ has conditional residual bias at most $\epsilon+F\rho$ and initial value at least $v_*-\rho$. Use that point throughout the confidence proof, enlarge $\epsilon$ as indicated and add $\rho N$ to (10). All net points retain exact normalization. A Euclidean net of size at most $(1+2R/\rho)^D$ exists by the disjoint ball argument. This is a statistical discretization and may be computationally expensive. The grid evaluations still cost only $O(Md)$ operations per episode to sum given the features, in addition to the action maximizations and observed rewards. One can cap the number of updates at $K$, returning a fallback after the cap. This preserves the guarantee in the confidence event and bounds the storage for the tests by $O(KD)$ real numbers, excluding the description of the class.

**Imperfect realization.** The same proof works if one member $\bar\theta$ has initial error at most $\rho_v$ and $\|q_{\bar w}-q_*\|_\infty\le\rho_q$. Suppose the true $f$ satisfies the assumed quadrature condition and all candidates still satisfy (4) and normalization. Then $\bar\theta$ has bias at most $\epsilon+\rho_v+2T\rho_q$ by the absolute weight bound. Use that allowance in (7), and add $\rho_v N$ to (10). This shows explicitly how model error enters. Refining the grid cannot remove a nonzero approximation floor.

**Kernel complexity.** The feature vector can instead be a continuous feature map into a real Hilbert space, with the same norm bounds. Use a compact candidate class in the resulting parameter space, including the real intercept. The proof of (9) only takes place on a finite span. For a predetermined upper bound $\Gamma_N$ on
$$
 \log_2\det\left(I+\sum_i X_i X_i^\top\right)
$$
take $K=1+\lceil\Gamma_N\rceil$. The determinant acts on the data span. The bound must hold for all realized block sequences, including a possible $K$-th crossing. It is enough to allow
$$
 X_i=R\sqrt{m_i}\,b_i,\qquad \sum_i m_i\le N
$$
where each $b_i$ is a linear combination of the intercept direction and action-feature vectors in the feature summand with sum of absolute coefficients at most $F$. This follows by averaging the features in a block and using $\lambda_m\ge\sqrt m$. The $b_i$ in this display are generic vectors giving the data bound, unrelated to the parameter differences in (9).

For example assume a fixed rank-$j$ orthogonal projection including the intercept approximates every feature to norm error at most $\zeta_j$. Then one can take
$$
 \Gamma_N=j\log_2(1+R^2 F^2 N)+
 R^2 F^2 N\zeta_j^2/\log 2 .
 \tag{13}
$$
To see this, use the Gram determinant on the block indices. It splits as the determinant of identity plus the projected Gram times that of identity plus the residual Gram conjugated by the inverse square root of identity plus the projected Gram. The first factor uses the rank and trace bounds. The natural log of the second is at most the trace of the residual Gram, bounded by the sum of the squared projection errors on the $X_i$. This proves (13). When $\zeta_j=O(j^{-\beta})$ with $\beta>1/2$, choosing $j$ of order $N^{1/(1+2\beta)}$ makes the learning term in (10) sublinear up to logarithms, even before using finer spectral information. The grid must still be refined to control the linear-in-$N$ terms.

The determinant argument and the elimination scheme use ideas from [bilinear classes](https://proceedings.mlr.press/v139/du21a.html). Here an entire episode supplies one scalar validation residual. The object represented in the feature space is the optimal advantage. An effective dimension for the reward alone cannot replace that requirement.

## 6. Paying for both learning and waiting

We use one family for the two terms of (2). Work on $[0,1]$ with independent Brownian motions and state $(Y,Z)$ starting at $(0,0)$. In this section $Y$ denotes a state coordinate. Take $p\ge1$, actions $(a,v)$ with $|a_i|\le1/\sqrt p$, $|v|\le1$, an unknown sign vector $\xi\in\{-1,1\}^p$ and $\theta=\rho\xi/\sqrt p$ for $0\le\rho\le1$. Put
$$
 u(y)=\tanh y,\qquad w(y)=1-u(y)^2,\qquad
 \sigma(y,v)=1+v u(y)/4 .
$$
Use
$$
\begin{aligned}
 dY &=\big(\sigma(Y,v)^2u(Y)+\theta^\top a\big)\,dt+\sigma(Y,v)\,dB,\\
 dZ &=dW,\qquad h(y,z)=u(y)/8,\\
 r(y,z,a,v)&=-\rho w(y)/8-(v-\sin z)^2/8 .
\end{aligned}
$$
The time-independent value is $V=u(y)/8$ and
$$
 q_*(y,z,a,v)=\tfrac18\big[w(y)(\theta^\top a-\rho)-(v-\sin z)^2\big].
 \tag{14}
$$
Indeed $u''=-2u w$ cancels the drift term containing $\sigma^2$. The residual is nonpositive with equality at $a=\xi/\sqrt p$, $v=\sin z$. This feedback is admissible for the unrestricted optimum, proving the value claim by (3). In particular the value at the start is zero. Even revealing the value and the radius $\rho$ to the learner does not avoid the lower bound.

**Regularity.** This is an elliptic, nonlinear diffusion with a controlled variance, bounded coefficients and bounded Lipschitz constants independent of $p$. Use features $(w(y)a,w(y),(v-\sin z)^2)/5$ and coefficients $5(\theta,-\rho,-1)/8$. The candidate set can contain all sign vectors and all radii in $[0,1]$, each with start prediction zero. It is compact, has dimension of the linear representation $d=p+2$, has bounded norm and obeys normalization and (4) uniformly, including for candidates other than the truth. The class of rewards can also be given explicitly with bounded dimension.

For (11) in either observation model it suffices to check polynomials in $u(y)$ of degree initially at most two and a trigonometric polynomial in $z$ of degree two. In the coordinate $u$ the held-action generator has drift $(1-u^2)\theta^\top a$ and second derivative coefficient $\sigma^2(1-u^2)^2/2$. On polynomials of degree $m$ its application increases degree by at most four and multiplies the sum of absolute coefficients by at most $C(m+1)^2$, by differentiation and multiplication. Iteration gives the bound $C_1 C_2^j(j!)^2$ since $|u|\le1$. On the trigonometric part the operator is $\tfrac12\partial_{zz}$, with at most exponential growth of these norms. The functions and all derivatives at every fixed order are bounded, justifying the integrations. Thus fixed constants and $\nu=1$ suffice.

**Learning.** Put $\rho=c\min(1,p/\sqrt N)$ for a small absolute $c>0$. For two sign vectors differing at coordinate $i$, the relative entropy of the entire $N$-episode experiment in either direction is at most
$$
 \frac12 N\left(\frac{2\rho}{(3/4)p}\right)^2 .
 \tag{15}
$$
Grant continuous state observations, all observed rewards, and include the learner's random seed. Conditional on the same history the action rule is the same, the two covariances agree, and only the drift of $Y$ changes, by at most $2\rho/p$. The running and terminal rewards are the same functions. The Brownian drift change formula gives (15) by integrating the squared normalized drift difference. The shifts are bounded so the exponential likelihood martingale is valid, and the conditional entropies add over restarts. More explicitly, on each hold condition on the starting data and action, change Brownian drift by the drift difference divided by $\sigma$, and use the conditional mean zero of the stochastic integral in the log likelihood under its own law. Passing to observations only decreases relative entropy. Pinsker's inequality gives total variation at most $1/4$ for small enough $c$.

Test the $i$-th sign by the sign of the current $a_i$, breaking ties positively. Under uniform signs, pairing neighbors in the cube gives error probability at least $3/8$ for every coordinate, episode and time. This is the usual hypercube lower bound. The loss in $\rho-\theta^\top a$ is at least $\rho/p$ per wrong coordinate. The factor $w(Y)$ cannot screen all these errors. Bounded drift and variance give $\sup\mathbb E Y_t^2\le C$ uniformly in policy and signs, so for a fixed large $D$ the chance of $|Y_t|>D$ is at most $1/8$. On the complement $w(Y_t)\ge w(D)>0$. Thus the first term of the loss in (14) contributes at least $c_1\min(N,p\sqrt N)$ in expectation under the uniform prior.

**Waiting.** At each grid point $t$ the chosen $v$ is kept for a full interval. For $0\le s\le\Delta$, the conditional mean squared tracking error is at least
$$
 \operatorname{Var}(\sin Z_{t+s}\mid Z_t)
  =\tfrac12(1-e^{-s})(1+e^{-s}\cos(2Z_t)).
$$
This follows from the normal characteristic function. Conditioning on the entire available history with the chosen control gives the same conditional variance by independent increments. Since $\mathbb E\cos(2Z_t)=e^{-2t}\ge0$, the expected error is at least a constant times $s$. Integrating and summing gives at least $c_2 N\Delta$ for every sign vector, including with all coefficients known.

Both losses are nonnegative and add in (3). Averaging over the signs before taking the worst case gives the desired lower bound. The argument also covers the additional mid-episode reading when the action can still change only at the original grid times. Thus the mesh exponent one cannot be improved uniformly in this regular class.

### 6.1. What a grid can hide from reward samples

Consider (2a). We give a second family with a different source of loss. It is enough to handle $M\le\sqrt N$, since otherwise $\sqrt d\,\Delta^k\le d/\sqrt N$. Write $\ell=\log(8NM)$. If $p<8\ell$, the term $\sqrt{p}\,N\Delta^k$ is already bounded by $\sqrt{8\ell}\,N\Delta$. In the remaining case take
$$
 \rho=\min\left(1,\sqrt{p/(8\ell)}\,\Delta^k\right),\quad
 \theta=\rho\xi/\sqrt p,\quad A=\{a:\|a\|_2\le1\}.
$$
For $s=\theta^\top a$, let $c(s)=\Delta^k\psi(s/\Delta^k)$ where $\psi$ is a fixed smooth function equal to the identity on $[-1,1]$ and zero outside $[-2,2]$, with $|\psi|\le2$. Put
$$
 \begin{aligned}
 b(t,a)&=s+c(s)(\cos(2\pi M t)-1),\\
 dY_t&=b(t,a_t)\,dt+dB_t,\qquad Y_0=0,\\
 h(y)&=u(y)/8,\qquad
 r(t,y,a)=w(y)(u(y)-\rho+s-b(t,a))/8.
 \end{aligned}
 \tag{15a}
$$
Here $u,w$ are as in (14). These rewards have magnitude at most one. If a nonlinear state equation is desired, observe the state $X=\zeta(Y)$ for the known smooth increasing bijection $\zeta(y)=y+\tfrac14\sin y$ and compose the rewards with its inverse. This is exactly a diffusion with drift $\zeta'(y)b+\zeta''(y)/2$ and volatility $\zeta'(y)$ at $x=\zeta(y)$. Both are smooth, bounded and Lipschitz, the volatility is uniformly positive, and the experiments are equivalent at every observation. We work in the $Y$ coordinate.

The value $u(y)/8$ and the normalized advantage
$$
 q_*(y,a)=w(y)(s-\rho)/8
$$
follow from cancellation in (3). Taking $a=\xi/\sqrt p$ always gives zero residual. Features $w(y)(a,1)/2$ suffice, with zero padding allowed, and the candidate class can include all directions and radii in the unit ball with the intercept fixed at zero and coefficient of the last feature equal to minus the norm of the first $p$ coefficients. All Lipschitz and first-order bounds are uniform for fixed $k$. In particular $c'$ is uniformly bounded, and time derivatives of $b$ through order $k$ are bounded by constants depending only on $k$. The functions $u,w$ have bounded derivatives at each fixed order. Thus $D_a^k(q_*-r)$ is uniformly bounded at fixed $k$ by expanding $(\partial_t+b\partial_y+\tfrac12\partial_{yy})^k$. This gives the required weak order, also after the change of coordinate. We assume no uniform bound on all higher derivatives. The examples can be placed in a single class by allowing the integer frequency to vary. At each mesh we take that frequency equal to $M$.

Now reveal all grid states and the rewards for every action at those times. At a grid point $b=s$, so the reward never reveals $\xi$. Over a grid interval on which $|s|\le\Delta^k$, the drift integrates to zero. The endpoint increments are exactly those of Brownian motion. This is an equality of sampled experiments up to the first action outside that range, even with a known $\rho$.

Run the algorithm on a reference path with zero drift, the same rewards at grid points and the same seeds for decisions and Brownian increments. The resulting $NM$ actions are independent of a uniform random $\xi$. For any of these actions, conditional on that reference run, the sign sum has tail
$$
 \Pr(|s|>\rho\sqrt{2\ell/p})\le2e^{-\ell}
$$
by the sub-Gaussian bound for a Rademacher sum. A union bound gives probability at least $3/4$ that every action satisfies
$$
 |s|\le\rho\sqrt{2\ell/p}\le\min\{\rho/2,\Delta^k\}.
$$
By induction the actual grid decisions then all coincide with the reference decisions. The state inside each interval may be different. Its second moment is bounded by an absolute constant, since $|b|\le5$. Choose $D$ fixed so that $\Pr(|Y_t|>D)\le1/4$ at any time under the actual law. With probability at least $1/2$ at each time the negative advantage is at least $w(D)\rho/16$. Taking expectations in (3) and averaging over signs gives a worst-case lower bound of $w(D)N\rho/32$.

Together with Section 6, taking the maximum of the lower bounds and using $d=p+2$ gives (2a) up to logarithms in $2N$. Each lower experiment has a known feature class of the stated size. The supremum is over the allowed instances including their known classes. The aliasing argument uses the actual reward **at the grid times**. An exact integral of the reward over even a single episode need not agree across this coupling.

### 6.2. An invisible change of clock even with exact returns

One might hope that an exact return would always remove the extra factor in (2a). We now obtain the same lower bound up to logarithms with **zero running reward**. This version uses a time-varying volatility. Its variation in one interval is $O(\Delta^{k-1})$. The coefficient bounds in space, ellipticity and the stipulated weak bounds are uniform. For $k=1$ the time Lipschitz constants of the volatility and the tail correction in the drift need not be uniform. Section 6.1 gives a simpler alternative with uniform time Lipschitz constants for sampled rewards.

Again take $M\le\sqrt N$. Put $J=8NM$. We may assume $p\ge24\log J$, since otherwise the waiting loss already suffices up to logarithms. Choose $J$ unit sign vectors $a_i\in\{\pm1/\sqrt p\}^p$ with
$$
 |a_i^\top a_j|\le b=\sqrt{6\log J/p}\le1/2\quad(i\ne j).
$$
Independent random sign vectors work with positive probability by the sign tail bound and a union bound over pairs. Thus distinct actions are at least one apart. The controller chooses a pair $(a_i,v)$ where $\|v\|_2=1$ in the plane. The unknown index $j$ determines
$$
 \rho=\tfrac1{100}\min(1,\Delta^k/b),\quad B=1+\rho,\quad
 s=\rho a_j^\top a_i,\quad H_v(z)=v^\top(\cos z,\sin z).
$$
Off the hidden index, $|s|\le\min(\rho/2,\Delta^k/100)$. The controller must both identify a direction $a_i$ and track an angle.

**Matching a transition.** We first work without a tail correction. We want the drift of $Y$ to be $-B+(1+s)H_v(Z)$. Yet for every $i\ne j$ we want the *same* end-of-interval transition, independent of $s$. The angle $Z$ will run on a different clock inside the interval.

Use local physical time $0\le t\le\Delta$. For $i\ne j$, set
$$
 r_\Delta=\frac{4\pi\Delta}{16\pi^2+\Delta^2},\qquad
 \lambda=\frac{-s}{(1+s)\Delta^{k-1}r_\Delta}.
$$
Here $r_\Delta\ge\Delta/14$ and $|\lambda|<1/4$. Define the physical time $t$ as a function of the Brownian time $u$ by
$$
 t=\int_0^u [1+\lambda\Delta^{k-1}\sin(2\pi x/\Delta)]\,dx.
$$
Write $u=\tau(t)$ for the inverse and $c(t)=\tau'(t)$. Both clocks agree at the endpoints and $4/5\le c\le4/3$. Define $g$ by
$$
 g(0)=0,\qquad g'-c g/2=1+s-c.
 \tag{15b}
$$
Then $g(\Delta)=0$. Indeed the ratio of the integrals of $e^{-u/2}\sin(2\pi u/\Delta)$ and $e^{-u/2}$ over this interval equals $r_\Delta$ by direct integration. Thus
$$
 (1+s)\int_0^\Delta e^{-\tau(t)/2}dt
 =(1+s)(1+\lambda\Delta^{k-1}r_\Delta)\int_0^\Delta e^{-u/2}du
 =\int_0^\Delta e^{-\tau(t)/2}c(t)\,dt .
$$
This is the integrating factor identity for (15b). Both $c,g$ extend smoothly by periodicity, using the differential equation and equality at the endpoints. The integral solution also gives $|g|\le5\Delta$. For $i=j$, simply set $c=1,g=0$ and keep $s=\rho$. We do not impose (15b) there.

For independent Brownian motions $U,W$ the uncorrected dynamics are
$$
 \begin{aligned}
 dZ&=\sqrt c\,dW,\\
 dY&=(-B+(1+s)H_v(Z))\,dt+
             \sqrt c\,(dU+g H_v'(Z)\,dW).
 \end{aligned}
 \tag{15c}
$$
For an off-index action, start at $(y,z)$ and use independent standard Brownian paths $\widehat U,\widehat W$ in Brownian time. Then the solution in law is
$$
 \begin{aligned}
 Z_t&=z+\widehat W_{\tau(t)},\\
 Y_t&=y-Bt+\widehat U_{\tau(t)}
       +\int_0^{\tau(t)} H_v(z+\widehat W_x)\,dx+g(t)H_v(Z_t).
 \end{aligned}
 \tag{15d}
$$
This follows from the deterministic clock change and Itô's formula, since $H_v''=-H_v$ and (15b) changes the drift coefficient from $c$ to $1+s$. At the end of a hold of one grid interval, (15d) has no dependence on $s$. The Brownian paths used here are a coupling device. They are not supplied as observations.

**Keeping the payoff bounded.** Let $D=16+\sqrt{2\log(32N)}$. Choose a smooth odd function $\beta_D$ equal to zero on $[-D,D]$, taking values in $[0,1]$ on the positive half-line and equal to one for $y\ge D+1$. Use translates of a fixed smooth step, so derivatives are uniformly bounded at each order. Define
$$
 f_D(0)=0,\qquad f_D'(y)=(D+2)^{-1}\exp\left(-\int_0^y\beta_D(x)dx\right).
$$
Then $|f_D|\le1$ by integration over the middle region, the transition and the exponential tail. Set $h(y,z)=f_D(y)$, $r=0$, start from $(0,0)$ and add
$$
 \tfrac12 c(1+g^2 H_v'(Z)^2)\beta_D(Y)
$$
to the drift of $Y$ in (15c). This corrects the drift only outside the middle region. Since $f_D''=-\beta_D f_D'$, Itô's formula now gives
$$
 V(y,z)=f_D(y),\qquad
 q_*=f_D'(y)[-B+(1+s)H_v(z)] .
$$
The maximum is zero and is attained by the admissible feedback $i=j$, $v=(\cos z,\sin z)$. The value claim follows as before. Use known features
$$
 \tfrac12 f_D'(y)(1,H_v(z),H_v(z)a_i)
$$
and the $J$ possible coefficient vectors $2(-B,1,\rho a_j)$ with intercept zero. They satisfy the same uniform norm and normalization conditions with $d=p+2$. The entire value function can be given to the learner.

The triangular diffusion matrix and its inverse are uniformly bounded since $|g|\le5$. The coefficients are smooth and bounded with uniformly bounded spatial derivatives of every fixed order. The separation of the finite actions ensures a uniform Lipschitz bound in $a_i$. Smooth extensions in the action variables are possible using disjoint fixed-radius neighborhoods of the code points, with the volatility extended by smooth interpolation of its triangular factor with identity. For the time derivatives observe that
$$
 c(t)=\big[1+\lambda\Delta^{k-1}\sin(2\pi\tau(t)/\Delta)\big]^{-1}.
$$
In time rescaled by $\Delta$, the inverse clock divided by $\Delta$ has bounded derivatives of each positive order by implicit differentiation, since the forward derivative stays above $3/4$. Thus each positive derivative of $c$ of order $j'$ in physical time is bounded by $C_{j'}\Delta^{k-1-j'}$. The derivatives through order $k-1$ are uniformly bounded. Equation (15b) gives the required bounds for $g$ as well. All candidates are independent of physical time. Consequently the held-action operator iterated $k$ times on their advantages uses at most $k-1$ time derivatives of the coefficients, giving a uniform bound at each fixed $k$. This proves (4) and (11) at order $k$. In particular for $k\ge2$ even the time Lipschitz constants of the coefficients are uniform.

**Cost of missing the index.** Run the learner with the reference transition given by (15d) at endpoints, with the observed terminal payoff $f_D(Y_1)$. This reference is independent of a uniform hidden index. With probability at least $7/8$ none of the $NM$ selected indices is the hidden one, by counting the queried set. Independently of the choice of index, the driving Brownian pieces $\widehat U$ can be concatenated in each episode into a standard Brownian path of length one. By reflection and a normal tail bound, with probability at least $7/8$ all $N$ such paths have supremum in absolute value at most $\sqrt{2\log(32N)}$. We need no independence of these two events.

On the intersection, of probability at least $3/4$, the actual experiment can follow the reference exactly at all grid times. Indeed, concatenate (15d) within each episode. The absolute drift contribution from $Bt$ and the integral is at most $B+1$ over the whole episode, and the extra term with $g$ vanishes at grid points and is bounded by five between them. Thus $|Y|<D$ throughout and the tail correction never applies. Induction using the same learner seeds gives the asserted equality of observations, including the exact returns. On this event $-q_*\ge\rho/(2(D+2))$ throughout. Elsewhere $-q_*\ge0$. Taking expectations of the **integral** in (3), without conditioning the martingale identity on this event, gives worst-case expected regret at least $3N\rho/(8(D+2))$. This completes the lower bound in (2a) up to logarithms for both feedback conventions.

This example grants observation of the full state at every grid time. An integral of an arbitrary state feature, observation of the noise path, or an extra off-grid state can distinguish experiments that agree on this grid. These stronger sensors are outside the lower bound.

## 7. A small parameter count can conceal exponentially many experiments

Let the action set be the closed Euclidean unit ball in $\mathbb R^d$. A maximal $1/2$-separated set has cardinality $J\ge 2^d$, since balls of radius $1/2$ centered at its points cover the unit ball. Denote the centers by $\theta_j$. Fix a smooth function $\chi:[0,\infty)\to[0,1]$ supported in $[0,1/16]$ with $\chi(0)=1$, zero at the right endpoint. Use the scalar process starting at zero
$$
 \begin{aligned}
 dY_t&=(\tanh Y_t+\mu_\theta(a_t))\,dt+dW_t,\\
 \mu_\theta(a)&=\chi(\|a-\theta\|^2),\qquad
 h(y)=\tanh y,\qquad r=0 .
 \end{aligned}
 \tag{16}
$$
The unknown parameter can range over the whole ball. The family has bounded drift and unit volatility, with smooth bounded-derivative dependence on the state and on the action and parameter. For each fixed derivative order the multilinear operator bounds are independent of the dimension, by the chain rule and the bounded first and second derivatives of squared distance on the product of balls. Only $d$ parameters are needed and the reward function never changes.

For any policy the expected terminal payoff is
$$
 \mathbb E_\theta\int_0^1 w(Y_t)\mu_\theta(a_t)\,dt
$$
by the same cancellation as in Section 6. Playing the center throughout gives expected payoff at least $c_0>0$, uniformly, since the bounded drift and unit noise keep at least half the mass in a fixed compact interval at every time. We need no claim of optimality of that action. Under a reference law with $\mu=0$ every policy has expected payoff zero.

Let $\mathbb P_j,\mathbb P_0$ denote the laws of all $N$ episodes at center $j$ and at the reference, respectively, including the policy seed. Use continuously observed paths. By the Gaussian drift change formula,
$$
 \sum_{j=1}^J \mathrm{KL}(\mathbb P_0\,\|\,\mathbb P_j)
 \le \frac12\mathbb E_0\sum_{i=1}^N\int_0^1
             \sum_{j=1}^J \mu_{\theta_j}(a_{i,t})^2\,dt
 \le N/2 .
 \tag{17}
$$
This direction of relative entropy is important. At each time a common action on the reference path can touch at most one open support. Adaptively searching over many actions within an episode does not change the occupancy bound. The change of measure applies to bounded-progressive drift shifts with the same nonanticipating strategy in each experiment. One may condition on the independent seed and concatenate episodes. The reference drift is independent of actions and is globally Lipschitz. Changing back to the reference also identifies the path law for bounded observation-dependent shifts.

The absolute realized sum of terminal rewards is at most $N$. Averaging its comparisons with the reference and using Pinsker followed by Cauchy–Schwarz bounds its mean under a uniform choice of center by $N\sqrt{N/J}$. Hence some center gives expected regret at least $c_0 N/2$ whenever $N\le c_0^2 J/4$. This proves Theorem 2 by taking $N$ exponential in $d$ and the mesh as fine as desired. It also rules out a uniform high-probability bound of smaller order with arbitrarily small fixed failure probability, since the total value gap is bounded by $2N$.

**Finite smoothness budgets.** Even at fixed dimension there is an obstruction to a dimension-independent learning exponent across the unstructured classes. Enlarge the parameters by a scale $0<\lambda\le1$. Replace the bump by
$$
 \lambda^s\chi(\|a-\theta\|^2/\lambda^2)
$$
for any fixed integer $s\ge1$. All members are smooth with uniform derivative bounds through order $s$ in the action and location. Use centers separated by $\lambda/2$, so $J\ge(2/\lambda)^d$. The comparison payoff at the correct center is at least $c_0\lambda^s$. To avoid losing this scale in the testing step compare the **integrated occupancy**
$$
 G_j=\sum_i\int_0^1 \chi(\|a_{i,t}-\theta_j\|^2/\lambda^2)\,dt
$$
between the reference and each alternative. It lies in $[0,N]$, its reference mean averaged over $j$ is at most $N/J$, and the bound in (17) becomes $N\lambda^{2s}/2$. The average payoff is at most $\lambda^s$ times the average alternative occupancy, hence at most
$$
 N\lambda^s\left(1/J+\tfrac12\sqrt{N\lambda^{2s}/J}\right).
$$
Choose $\lambda$ a sufficiently small constant times $N^{-1/(d+2s)}$. For large $N$ the resulting lower bound is of order $N^{(d+s)/(d+2s)}$. This scaled family has no uniform derivative bounds of all orders. The fixed-width example (16) has those stronger bounds and already excludes the proposed polynomial dependence on a raw parameter count.

The lower constructions do not assert a small linear dimension for the optimal advantage. Keeping that distinction is essential for interpreting (1)–(2).

## 8. Relation to prior results

### Source and criterion

[Jia and Zhou, Section 6](https://arxiv.org/pdf/2111.11232v1#page=31) raise the dependence of episodic regret on the **length** of the episode. The catalogue asks a more specific question in $N$ episodes and the grid width at physical horizon $T$. Equations (7) and (10) exhibit horizon factors for specified regularity, feature and payoff bounds. Those constants can themselves change with $T$. We give no universal optimal power of $T$. [Their little-q theory, equations (16) and (18)](https://arxiv.org/pdf/2207.00713v1#page=12) supplies a martingale characterization in an exploratory setting. We use the classical optimality equation for ordinary actions. Our analysis gives no convergence guarantee for their particular policy iteration or for a specified training implementation.

The LQ literature provides important benchmarks. The frozen [Basei, Guo and Hu version, Theorem 2](https://arxiv.org/pdf/2006.15316v1#page=12) gives order $N^{9/10}$ with logarithms. The [JMLR version with Zhang](https://jmlr.org/papers/v23/20-664.html) gives logarithmic regret. The versions differ materially. [Huang, Jia and Zhou, Theorem 4.2](https://yiliehuang.github.io/files/LQ_SICON_2025.pdf#page=15) give a model-free bound with power $3/4$ and logarithmic factors for their LQ class. Different information and structural assumptions prevent comparing these exponents as rates for one common class.

[Tang and Zhou, Theorems 10, 13 and 14](https://www.jmlr.org/papers/volume27/24-1928/24-1928.pdf#page=21) give quantitative regret bounds for diffusion q-learning. Their semi-q-learning analysis uses value and reward information. Corollary 11 gives a realizable Lipschitz example with episode exponent $3/4$, and footnote 11 describes an extra cumulative term of order $nM^{-\rho_\phi/2}$ in (49) for $n$ episodes and $M$ equal intervals. In that paper $\Delta$ denotes approximation error. For joint stochastic approximation they impose stability and regularity hypotheses. In particular [equation (58)](https://www.jmlr.org/papers/volume27/24-1928/24-1928.pdf#page=27) compares actual learned policies with the original unregularized optimum, with linear terms for approximation and exploration bias and temperature dependence in the constants. The footnote concerns (48)–(49). Our distinct question is the joint worst-case dependence on representation size, episodes and mesh for the specified information, using optimistic elimination.

Fixed-time observation can conceal distinct continuous-time laws. [Duffie and Glynn, page 14](https://web.stanford.edu/~duffie/dg.pdf#page=14) discuss this aliasing problem and the role of random sampling in identification. In Section 6.2 the hidden index controls which action can escape the common transition. Other actions preserve the uncorrected transition while changing their continuous-time advantage.

### Continuous-time discretization and learning

* [Jakobsen, Picarelli and Reisinger, Proposition 2.4](https://arxiv.org/pdf/1901.01193v1#page=6) already obtain first-order piecewise-constant policy accuracy under additional smoothness and discuss maximality. They give order $1/4$ in a broader setting. Section 6 gives an explicit smooth elliptic waiting loss in a family that also carries a statistical lower bound. Sections 6.1–6.2 concern indistinguishability to a learner.
* [Mou and Zhu, equation (9)](https://arxiv.org/pdf/2407.05966v1#page=6) use polynomial interpolation in a continuous-time policy evaluation method. [Work on the choice of temporal resolution](https://arxiv.org/abs/2212.08949) analyzes finite-data Monte Carlo evaluation in linear quadratic systems. The integration tools in Section 4 are classical. We use a bounded absolute weight sum for growing order and apply high accuracy only to the true moment under the policy being tested.
* [Bayraktar and Kara](https://arxiv.org/abs/2203.07499) analyze approximate Q-learning for controlled diffusions. [Subsequent work on quantized Q-learning](https://arxiv.org/abs/2603.13155) addresses discounted and ergodic criteria. [Mou](https://arxiv.org/pdf/2602.06930v1#page=1) develops model-free fitted q-learning with off-policy oracle inequalities and discretization terms using ellipticity. [Ma, Wang, Zhang and Zhou](https://arxiv.org/pdf/2609.14972v1#page=1) study convergence for exploratory stochastic control with unknown drifts and rewards. The target here is cumulative finite-episode policy regret, including exploration. The upper proof uses the moment identity and regularity directly and has no separate dependence on an inverse ellipticity constant.
* [Blanchet, Hao and Xu](https://arxiv.org/pdf/2610.36758v1#page=1) prove frequency-uniform logarithmic regret under conditions on critics and derivatives, with a model-based specialization. Their comparator is the optimal policy of the Euler model. Here the observations come from the actual diffusion, and we charge for executing a grid policy against continuous control. [Bayraktar, Han and Zhang](https://arxiv.org/pdf/2604.10958v1#page=1) treat online learning on diffusion-generated data, a different role for the diffusion.

### What the reductions use

[OLIVE](https://proceedings.mlr.press/v70/jiang17c.html) and [BiLin-UCB, Section 4](https://proceedings.mlr.press/v139/du21a/du21a.pdf#page=6) are predecessors for the optimistic tests. The determinant argument, martingale concentration and linear parameter geometry are standard. Equation (3) lets us use a realized sum of features from one whole trajectory and a scalar return. Controlling just the true and the currently executed residual sequences allows the class radius to enter (7) logarithmically.

The [hypercube argument in Bandit Algorithms, Chapter 24](https://tor-lattimore.com/downloads/book/book.pdf) underlies Section 6. The nearly orthogonal directions and the scale of error amplification in Section 6.2 follow the geometry of [Lattimore, Szepesvári and Weisz](https://proceedings.mlr.press/v119/lattimore20a.html) for approximate features. Here the advantage is **exactly** linear. The discrepancy is created by the observation grid. The packing and finite smoothness exponent of Section 7 have classical counterparts in continuum bandits, including [Singh](https://proceedings.mlr.press/v130/singh21a.html) and [Liu, Wang and Singh](https://proceedings.mlr.press/v130/liu21f.html). Our change-of-drift calculations allow continuous state observation and charge for fractional time spent on each action.

We offer the class-dependent regret guarantees, the grid experiments and the separation of parameter counts as a proposed answer. Priority is unestablished. The generality of a claim about nonlinear diffusions depends on which complexity and uniform smoothness bounds are actually imposed.
