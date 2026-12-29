# What the current population remembers

## 1. Results and information structure

Does an exact equilibrium of a large game have to lie within a power of $1/N$ of the limiting equilibrium set? Can every weak mean field equilibrium be obtained using just the **current** vector of player states? These are different questions. The answers proposed here are as follows.

* There is no general rate of the stated kind, even with smooth bounded data and exact finite equilibria. Section 19 obtains the same obstruction when a player's own state is excluded from the measure argument. It gives a sharp logarithmic order in a particular block. There need not be a canonical selection. In one example all exact equilibria have the same state law for each fixed $N$, but that law has two different subsequential limits.
* With no common noise, **all** weak mean field equilibria in the model below can be recovered by Markovian approximate Nash profiles. The construction permits actions which have no effect on the drift on entire time intervals.
* With common noise, the general converse is **false**. Even a strong equilibrium can be inaccessible. We give an exact criterion for a class including a passive initial interval followed by a game in which actions can affect the drift on a dense set of times. In particular, if the latter property holds throughout, all weak equilibria can again be recovered. Theorem 7 extends the criterion to any number of interruptions during which drift vanishes.
* In a smooth game without common noise we give a symmetric implementation of an equilibrium outside mixtures of strong equilibrium flows. The maximum gain and approximation error are both $O((\log N/N)^{1/6})$.

We use the distinction in [Lacker and Le Flem, pp. 4, 6–9](https://arxiv.org/pdf/2107.03273v1#page=4). An individual Markov strategy in the finite game is a Borel function of time and the current **labelled** vector. The game is symmetric. The strategies need not be permutation equivariant. No path, extra common signal, persistent private variable or random initial partition is supplied to these strategies. Agents can have different roles. The approximation error in the Nash inequalities is uniform over **all** players, including the ones whose coordinates are used to generate randomness. In the positive constructions the inequalities hold even against unilateral deviations using the history of the full state vector.

The [signal-assisted converse in Theorem 2.12 of Lacker and Le Flem](https://arxiv.org/pdf/2107.03273v1#page=10) and the [path-dependent converse in Theorem 2.12 of Djete (2021 preprint)](https://arxiv.org/pdf/2108.02992#page=9) are important antecedents. See in particular [Djete, p. 6, remark (iii)](https://arxiv.org/pdf/2108.02992#page=6) on the difference between a control on paths and one on current states. [Djete's 2026 Theorem 2.17](https://arxiv.org/pdf/2605.14901v1#page=11) already gives a Markovian approximation with current positions. Section 18 compares the targets. Here we require a prescribed law of whole paths and control the largest individual gain. The issue is how a current state can carry information about past random choices, and when this fails.

### Model

Write $X^i$ for player $i$'s state in $\mathbb R^d$, and $m^N_t=N^{-1}\sum_i\delta_{X^i_t}$ for the empirical measure. The dynamics and reward to be maximized are
$$
 \begin{aligned}
 dX^i_t&=b(t,X^i_t,m^N_t,a^i_t)\,dt+\sigma\,dW^i_t+dZ_t,\qquad Z_t=\sigma_0 B_t,\\
 J_i&=\mathbb E\left[\int_0^T f(t,X^i_t,m^N_t,a^i_t)\,dt+g(X^i_T,m^N_T)\right].
 \end{aligned}                                                       \tag{1}
$$
Here $T>0$ is fixed, $\sigma$ is an invertible constant matrix and $\sigma_0$ is constant, possibly zero or singular. The standard Brownian motions $B,W^1,\ldots,W^N$ are independent. The initial states are iid with law $\lambda$ of finite moment of some order $p'>2$, independent of the noises. The action set is a compact metric space. Use bounded continuous $b,f,g$, uniformly Lipschitz in state and measure, with the $1$-Wasserstein metric on measures. Assume the attainable pairs of drift and lower bounds on reward form a convex set for fixed $(t,x,m)$, i.e.
$$
 \{(b(t,x,m,a),r):a\in A,\ r\le f(t,x,m,a)\}
 \text{ is convex}.                                                   \tag{2}
$$
These are a regular version of the primary paper's assumptions. The statements for strict controls use (2). One can instead apply them to the game with compact relaxed action space and averaged coefficients, if that is the game of interest. Constants need not be uniform over games.

Let $\mathcal E$ be the set of laws of the continuous **flow** $m$ in weak semi-Markov mean field equilibria, as in [Definition 2.6](https://arxiv.org/pdf/2107.03273v1#page=8). In brief, a representative player takes $(m,B)$ as exogenous and uses a feedback depending on time, current individual state and the histories of the measure flow and common Brownian motion up to that time. The initial state and idiosyncratic Brownian motion are independent of each other and of the full signal. $B$ remains Brownian in the joint filtration. Consistency means that the conditional law at time $t$ given the signal through $t$ equals $m_t$. The feedback must be optimal among the indicated alternatives. A strong equilibrium has $m$ adapted to $B$ alone. In the absence of common noise, the formulation without $B$ suffices. The proofs below also allow unused Brownian coordinates in the signal.

We measure flow distance by $\sup_{t\le T}W_1(m_t,\tilde m_t)$, and distance of laws by the induced $1$-Wasserstein metric. All lower bounds on rates below use a single terminal observable. The obstruction involving common noise uses the joint law at three times. We distinguish a law of $m$ from a prescribed joint law of $(m,B)$. We ask for the former, allowing a choice of representation when necessary.

Under these hypotheses [Lacker and Le Flem's limit theorem](https://arxiv.org/pdf/2107.03273v1#page=10) places subsequential limits of Markovian $\varepsilon_N$-Nash equilibria, $\varepsilon_N\to0$, in $\mathcal E$ and gives the joint limit statement with the common noise. Moment bounds from (1) give uniform integrability in the metric used here. We address the rate, selection and converse.

## 2. Flat incentives make convergence arbitrarily slow

**Theorem 1.** Fix any positive sequence $r_N\to0$. There is one game with $C^\infty$ bounded Lipschitz data, non-monotone costs, multiple weak mean field equilibria and a sequence of exact finite Markovian Nash equilibria for which
$$
 \limsup_N \frac{\operatorname{dist}_{W_1}(\mathcal L(m^N),\mathcal E)}{r_N}
 =\infty.
$$
One explicit game gives a lower bound $c/\sqrt{\log N}$ for all large $N$, hence rules out every positive algebraic exponent at once. The drift can be affine in the action and the running cost strictly convex in it. We give both the slow coordinate and the interacting coordination game needed for these assertions.

Take $T=1$, zero initial conditions, independent unit noises, no common noise and $h(x)=\tanh x$. In one coordinate $dX^i=a^i dt+dW^i$, $0\le a^i\le1$. The running reward is $-c(a^i)$, and the terminal reward to every player is
$$
 m^N_1(h)=\frac1N\sum_j h(X^j_1).
$$
Here $c(0)=0$ and $c$ is strictly increasing and strictly convex. For the explicit example take
$$
 c(a)=\int_0^a\exp(-1/u^2)\,du
$$
on the action interval, with integrand zero at zero. It is smooth up to the endpoints.

In the limiting problem the terminal prize is exogenous. Every optimum uses zero drift almost everywhere. In a product with an independent game as in §3 the same conclusion holds. One can remove this effort without losing reward in the other coordinate, as justified below. Consequently $m_1(h)=0$ for every limiting equilibrium in this example.

In the finite game let everybody solve the individual stochastic control problem with running reward $-c$ and terminal reward $h/N$, using only the corresponding individual coordinate. Optimal Markov controls exist, as also follows from §3. This is an **exact** Nash profile. The entire contribution of the other states to the prize is unaffected by a unilateral change. The single-coordinate verification inequality holds in the enlarged filtration.

Write $J_N$ for the value in this individual problem, omitting the other coordinates' prizes. Since costs are nonnegative, comparison to constant effort $u\in[0,1]$ gives
$$
 \mathbb E\,m^N_1(h)\ \ge N J_N
 \ \ge \mathbb E h(W_1+u)-N c(u)\ \ge c_0 u-N c(u),                  \tag{3}
$$
where $c_0=\min_{z\in[0,1]}\mathbb E h'(W_1+z)>0$. Evaluation of $h$ in the terminal marginal is $1$-Lipschitz on flows. Thus (3) is a lower bound on distance to the **entire** equilibrium set. Take $u=(2\log N)^{-1/2}$ for $N\ge2$. Since $c(u)\le u e^{-1/u^2}$, the last expression is at least $c_0 u/2$ for large $N$.

For the arbitrary sequence let $u_j=2^{-j}$, $j\ge1$. Take a strictly increasing sequence $N_j$ with $r_{N_j}\le u_j^2$. We construct one cost with $c(u_j)\le c_0u_j/(2N_j)$. Use a smooth bump $\psi$ strictly positive on $(1/2,1)$ and zero off that interval. For $j\ge0$ put a positive multiple $d_j\psi(2^j a)$ into $c''(a)$. Take $d_j\le 2^{-j^2}$ and, for $j\ge1$, take its integral at most $2^{-j-2}c_0/N_j$. Every derivative of the sum converges uniformly. It is flat at zero. Every open subinterval of $[0,1]$ has positive integral. Integrate twice from zero with both constants zero. This gives strict convexity, strict increase, and
$$
 c(u_j)\le u_j\int_0^{u_j} c''(a)\,da
 \le u_j\sum_{k\ge j} 2^{-k-2}c_0/N_k \le c_0u_j/(2N_j).
$$
At $N_j$ the ratio in the theorem is at least $c_0/(2u_j)$. No parameter of the resulting game depends on the number of players.

This mechanism uses inclusion of the player's own state in the empirical measure in (1). A version of the prize using only other states would eliminate this particular incentive. Section 19 replaces it with a variance term from independent passive states.

## 3. Adding an interacting game with two branches

For the second coordinate take $dY^i=v^i dt+dU^i$ with $|v^i|\le K$, running reward $-(v^i)^2/2$ and terminal reward
$$
 K h(Y^i_1)m^N_1(h_Y),\qquad h_Y(x,y)=h(y).
$$
Here and below the empirical measure is the joint one. Add the rewards of the two coordinates and take a product action set. Choose $K>1/\mathbb E h(U_1)^2$. All data are smooth bounded Lipschitz on the indicated domains, including smooth dependence on measures via bounded smooth moments. For **costs** the Lasry–Lions terminal pairing contributed by the second coordinate is $-K(m(h_Y)-m'(h_Y))^2$. For two point masses differing only in the second coordinate, at $0$ and $y>0$, the displacement pairing of the individual gradients with the displacement is $-K y h'(y)h(y)<0$. The first-coordinate prize contributes zero to both tests.

For a deterministic guess $z$ of the terminal mean of $h_Y$, the second-coordinate value is
$$
 V(t,y)=\log\mathbb E\exp(K z h(y+U_{1-t})).
$$
For $|z|\le1$, $|V_y|\le K$. The heat equation verifies the maximization equation and the drift $V_y$ is optimal. The terminal distribution starting at zero is the normal law tilted by $\exp(K z h)$, by the heat martingale and Girsanov's formula. Consistency reduces to
$$
 z=\frac{\mathbb E[h(U_1)e^{K z h(U_1)}]}{\mathbb E[e^{K z h(U_1)}]} .
$$
The right side is odd, has derivative $K\mathbb E h(U_1)^2>1$ at zero and is less than one at one. There are positive and negative solutions. Use the full optimal diffusion flow for each and zero effort in the first coordinate. This gives two deterministic equilibria.

For any weak equilibrium, replacing the second-coordinate action by its conditional mean given the current second coordinate and signal history preserves its conditional marginals and weakly improves its quadratic running reward. For this projection use the conditional law of the state at each time and the forward equation, exactly as in §6. Here the original state and action given the full signal at a time have a law depending only on its past, by independence and strong solvability. The projected action requires no information from the first coordinate. Setting the first effort to zero then preserves all terminal rewards in the representative problem and saves its cost. This proves the assertion about *every* weak equilibrium used in (3).

### Exact equilibria for every finite population

For clarity, the existence argument in this example requires no uniform regularity as $N$ grows. For fixed $N$ solve the system on $\mathbb R^N$ for the second-coordinate value functions $V_i$, with terminal data $G_i(y)=Kh(y_i)N^{-1}\sum_j h(y_j)$. Its nonlinearity in the gradient rows $p^i$ is
$$
 F_i(p)=\max_{|v|\le K}\{v p^i_i-v^2/2\}
     +\sum_{j\ne i}\operatorname{clip}_{[-K,K]}(p^j_j)\,p^i_j .
$$
The system is $\partial_t V_i+\Delta V_i/2+F_i(DV)=0$. This map is locally Lipschitz and has at most linear growth, with constants depending on $N$. Clip the entries of $p$ at a large radius inside $F$ first. For a globally Lipschitz nonlinearity the heat integral equation on a backward interval of length $\ell$ contracts in the bounded function and bounded gradient norm for small enough $\ell$. Indeed the heat semigroup has sup norm at most one and its gradient has norm at most $C_N/\sqrt t$ on bounded functions. Iterate intervals up to time one. The gradients satisfy
$$
 M(t)\le C_N+C_N\int_t^1 (s-t)^{-1/2}(1+M(s))\,ds,\qquad
 M(t)=\max_i\|D V_i(t,\cdot)\|_\infty.
$$
The bound is independent of the clipping radius by linear growth. Iterating once reduces the double convolution to $\pi\int_t^1(1+M(s))\,ds$, giving a uniform bound by ordinary Gronwall. The clipping is therefore inactive for a sufficiently large radius.

For the first coordinate the same scalar heat argument uses $\max_{a\in[0,1]}(a p-c(a))$, globally Lipschitz. Strict convexity gives a unique continuous maximizing selector. To justify verification even for a merely continuous selector, regard the computed bounded source $F(DV)$ as fixed. The mild solution has bounded uniformly continuous spatial gradient, continuous in time in sup norm. This follows by contraction in the space of time-continuous functions with bounded uniformly continuous first derivatives, starting from the smooth terminal data. Approximate the source uniformly by smooth functions. The linear heat formulas then converge uniformly along with their gradients. Applying Itô's formula to those smooth solutions and passing to expectations gives the verification identity against any bounded adapted drifts. Pointwise maximization gives equality at the indicated feedback and the upper bound for every unilateral deviation. Bounded measurable drift and constant nondegenerate noise give well-defined state laws. The system and the construction are equivariant under relabelling.

Combine the two sets of feedbacks without cross-dependence. Against a deviation the other first coordinates evolve unaffected, and the second-coordinate verification inequality still holds. This constructs exact profiles in the product and proves Theorem 1.

## 4. Unique finite equilibrium laws need not select a limit

**Theorem 2.** One smooth bounded non-monotone game has a unique equilibrium state law at each finite $N$ and distinct limits of these laws along two sequences tending to infinity. Its limiting game has multiple equilibria.

Take $T=1$, zero initial states, unit independent noises, and no common noise. Use a passive coordinate $Y^i_t=U^i_t$ and a controlled coordinate $dX^i_t=a^i_t dt+dW^i_t$ with $|a^i_t|\le1$. Give the terminal reward $h(Y^i_1)m^N_1(h_Y)$ and running reward
$$
 a^i_t F(m^N_t(h_Y)),\qquad
 F(x)=
 \begin{cases}
 e^{-1/x^2}\sin(\log\log(e+x^{-2})), & x\ne0,\\
 0,&x=0 .
 \end{cases}                                                        \tag{4}
$$
The exponential dominates every derivative of the oscillating factor at zero. The data satisfy (2). The terminal cost violates both tests in §3. Here that violation occurs in the passive coordinate. The selection effect comes from the running reward and requires indifference in the limit.

For each $t>0$ the empirical signal has a density, since $h$ is strictly increasing with positive derivative. The zero set of $F$ is countable. A best response is always the sign of $F$ of the current signal. This is a Markov feedback. It is necessary up to a null set in time and probability because the signal and the terminal prize are action independent, even under deviations. Thus **every** exact equilibrium has the same state law, with all drifts equal. At infinite population the passive signal is identically zero. In particular both deterministic constant drifts $1,-1$ give limiting equilibria.

For each fixed $t>0$ write $L_N=\sqrt N\,m^N_t(h_Y)$. By the central limit theorem $L_N$ converges in distribution to a nondegenerate centered Gaussian. With probability arbitrarily close to one its absolute value is bounded above and bounded away from zero uniformly for large $N$. On any such fixed compact range
$$
 \log\log(e+N/L_N^2)-\log\log N \longrightarrow 0
$$
uniformly. Take $N_j^\pm$ to be the integer parts of $\exp(\exp(2\pi j+\theta_\pm))$, with $\theta_+=\pi/2$ and $\theta_-=3\pi/2$. The optimal drift tends to the corresponding sign in probability. By bounded convergence of the expected absolute errors in time, the integral of the error tends to zero in mean. On each subsequence couple to the system with the corresponding deterministic drift using the same noises. The expected supremum of the empirical $W_1$ distances vanishes. The iid comparison systems converge by the law of large numbers on path space with integrable supremum. Their mean flows have different terminal first-coordinate means.

This example concerns exact equilibria. An uncontrolled approximation tolerance can conceal the very small incentives in (4).

## 5. A criterion for recovery and an obstruction

We call a time $t$ **active** if for every $m\in\mathcal P_1(\mathbb R^d)$ there are $x,a,a'$ with
$$
 b(t,x,m,a)\ne b(t,x,m,a').
$$
The point and actions can depend on $m$. No uniform lower bound or controllability in all directions is required. Ordinary additive drift control in even one coordinate suffices.

**Theorem 3 (no common noise).** If $\sigma_0=0$, every law in $\mathcal E$ is a limit of empirical flow laws from Markovian $\varepsilon_N$-Nash equilibria with $\varepsilon_N\to0$ under (1)–(2). There is **no** activity hypothesis in this assertion.

**Theorem 4 (common noise).** Suppose for some $s\in[0,T)$ the drift vanishes before $s$ and active times are dense in $(s,T)$. At $s=0$ the first condition is empty. A flow law in $\mathcal E$ is recoverable as in Theorem 3 if and only if it has a weak equilibrium representation in which the following random elements are independent, with the first omitted at $s=0$.
$$
 \left(Z_t-(t/s)Z_s\right)_{0\le t\le s},
 \qquad \left((m_t)_{s\le t\le T}, (Z_t)_{s\le t\le T}\right).            \tag{5}
$$
In particular the converse holds for every weak equilibrium when active times are dense throughout. For an arbitrary inactive pattern with common noise we make no complete classification. Condition (5) remains necessary whenever the indicated passive prefix is present. The theorems concern existence and allow the number of players needed at a given accuracy to be very large.

### Necessity and a game with an inaccessible strong equilibrium

Under a Markov profile the vector of states at $s$ depends only on the initial states, the idiosyncratic motions through $s$ and $Z_s$. These are independent of the bridge in (5). Conditional on the vector at $s$, future solutions use only fresh noise increments and time. This follows also by weak uniqueness for the nondegenerate finite system with bounded Borel drift. Thus the bridge is independent of the second element of (5) at every $N$, including $Z_s$. Independence passes to joint weak limits, and the joint limit theorem cited in §1 gives necessity. The argument does not require continuity of the finite feedbacks.

Here is a smooth example with an active non-monotone interaction. Let $s=1$, $T=2$. Start everyone at zero, with independent unit idiosyncratic noises in both coordinates. The first coordinate has zero drift and additive scalar common Brownian motion $B$. The second coordinate $Y$ has no common noise and drift $\chi(t)v$ with $|v|\le1$. Take $\chi$ smooth, zero through time one and strictly positive thereafter. There is no running reward. Use the terminal reward $h(Y^i_2)m^N_2(h_Y)$ of §4. Set
$$
 C=B_{1/2}-B_1/2,\qquad D=\operatorname{sign}(C).
$$
After time one choose $v=D$. This is a strong equilibrium in the limiting game. Conditional on the common path, the terminal mean of $h_Y$ has sign $D$ by symmetry and strict increase. The choice gives the largest possible signed terminal state for each realization of the idiosyncratic noise, so is optimal. Both deterministic signs work as well.

No alternative joint representation of this flow law can repair (5). The first-coordinate mean of the flow is $B_t$ in every representation. The second-coordinate mean at two equals $D\int_1^2\chi(t)\,dt$. Thus the bridge predicts its sign without error. In fact the failure excludes approximation by **any** finite Markov profiles along a sequence $N\to\infty$. The bridge computed from the empirical first-coordinate means differs from the common bridge by a centered noise of variance $1/(4N)$. For any such profiles the latter bridge is independent of the terminal empirical second-coordinate mean. This property would persist in the limit, a contradiction.

The timing in this example matters. History-dependent strategies could remember $C$. Once the drift has been available for some time, even current-state strategies can store information in the population. We give details next.

## 6. Conditional laws and comparison tools

The rest of the proof establishes sufficiency in Theorems 3 and 4. In outline, first give one player a finite sequence of public symbols. These represent the relevant history to finite precision. We then remove the symbols from the finite players' observations. Pairs of groups will record them in small differences of their state laws. A separate step ensures that learning a future symbol a little early, or trying to influence it, gives vanishing gain.

We use several facts about the bounded, additive-noise model. Details matter because a feedback can be discontinuous in a player's own state. Write $C$ for finite constants depending on the model and time horizon, which may change between inequalities. A *script* specifies a Borel action as a function of time and own state, with any external inputs fixed. Probability kernels are chosen in measurable versions. All the path and action spaces used here are standard Borel.

### Frozen equations and a projection

For fixed common path $z$ translate the state by $-z_t$. Under a prescribed Borel drift field of bounded size the translated diffusion law is unique by Girsanov. One can equivalently use the bounded measurable drift strong solution theorem. The forward equation for its marginal laws is unique too. For the difference of two solutions use the heat integral equation. The gradient of the heat kernel has $L^1$ norm $C/\sqrt t$, giving the same convolution argument as §3 in total variation. The mild equation follows by testing against the backward heat evolution of smooth compactly supported functions, using cutoffs and taking limits. These arguments apply with a fixed continuous measure input. Laws are measurable and causal in measurable input scripts, for example by the heat iteration for marginals or the drift likelihood on Wiener space. Equivalently the graph of the unique law is Borel by the countably many martingale tests on continuous path space.

For an equilibrium, condition on the full original signal $(m,B)$. The translated conditional law at time $t$ is $m_t$ translated by $-Z_t$. Indeed the representative solution uses independent initial and idiosyncratic randomness and only signal history. Its conditional law up to $t$ depends only on that history. This follows by strong solvability or the conditional diffusion argument in [Lacker and Le Flem, Appendix A](https://arxiv.org/pdf/2107.03273v1). In particular the translated flow solves the forward equation path by path.

For Theorem 4, keep the **reduced** signal $(m_u,Z_u)_{s\le u\le t}$ for decisions at $t\ge s$. For Theorem 3 use just $m$ through $t$ and put $s=0$. We may take a representative feedback on this reduced signal that reproduces the conditional flows and earns at least the original expected reward. Here is a justification which does not presume that forgotten information is independent of the future of $m$.

For a smooth compactly supported test $\varphi$, define
$$
 I_t=\int\varphi(x-Z_t)m_t(dx).
$$
For $t>s$ its derivative almost everywhere is the conditional integral of the translated diffusion generator. The derivative is measurable from the reduced past by left differences. Conditional expectation of the generator identity given this past therefore preserves the left side. On the right disintegrate the joint law of time, reduced past, state and action to get a kernel of actions given the first three entries. The current state has law $m_t$ given either history. Thus the derivative is the integral against $m_t$ of the generator with the averaged drift. A countable dense family of tests and Fubini give these identities together, path by path, at almost every time. The initial equation at $s$ holds because $m_s$ is the translated free diffusion law there. For $s=0$ use $\lambda$. By (2) select a Borel action with this drift and reward at least the averaged reward, using compactness and measurable selection. More explicitly, the nonempty sections defined by the equality and reward inequality are compact with Borel graph, after choosing a default action on exceptional inputs. Values on exceptional inputs have no effect on the forward equation. Uniqueness for that equation proves consistency with the original flow for almost every full signal. The expected running reward weakly increases and terminal reward is unchanged. Before $s$, take an immediate maximizer of $f$ since the drift vanishes. These actions are admissible in the original problem, so the optimum is preserved.

We also use the projection for an **exogenous** signal $S$. The measure input $m^S$ is a causal function of $S$ and $Z$ is observed. The representative problem may include additional observations and randomization. Suppose the private initial condition and private Brownian path are independent of the signal, and at each time the conditional law of the future signal given the enlarged past is its law given the signal past alone. Suppose also the private Brownian motion remains Brownian upon initially enlarging the filtration by the whole signal. In this case testing the conditional state equation given the whole signal and projecting actions given time, state and signal past gives exactly the argument above. The conditional state and action law at each time is unchanged by conditioning further on the future signal. A semi-Markov feedback therefore does at least as well as the enlarged control. It suffices that these assertions hold off a finite union of intervals on which the tagged drift and reward are both set to zero, provided on those intervals the tagged path is a free path with the stated independence. We will specify the filtration on such intervals in §12.

For example the projection in §3 onto a coordinate uses a smaller state but keeps the original exogenous signal. The marginal forward equation in that coordinate only involves that coordinate and the projected action. This suffices even when the original feedback used several coordinates.

### Stability with a common script

We record estimates uniform in Borel scripts, which will also apply to actions given by a fixed function of history in a deviation. With common and signal paths fixed, let $P,Q$ be the laws of two translated diffusions with the same initial law and bounded progressive drifts $u,v$. Relative entropy through $t$ is
$$
 D_t(P\Vert Q)=\tfrac12\mathbb E_P\int_0^t
          |\sigma^{-1}(u_r-v_r)|^2\,dr.                               \tag{6}
$$
Drifts are evaluated on the **same** coordinate path. For any Lipschitz test of the current translated state of constant one, subtract its value at zero. Its second moments under both laws are uniformly bounded, including conditionally on fixed common paths, by bounded drift and the initial moment. Apply Cauchy to the difference of the two square roots of densities times their sum and use the squared Hellinger bound by relative entropy. It follows that $W_1^2$ of the two time-$t$ laws is at most $C D_t(P\Vert Q)$. Translating both back preserves the distance. Bounded payoffs at a common input differ in expectation by at most $C\sqrt{D_t(P\Vert Q)}$.

Given a common path and fixed scripts for finitely many groups of proportions $\lambda_g>0$ summing to one, solve for the mixture $m=\sum_g\lambda_g m^g$ of their state laws with this measure as input. Replacing candidate measure paths $m,\tilde m$ while keeping the scripts fixed changes each output law at $t$ by at most
$$
 W_1^2(\text{outputs at }t)\le C\int_0^t W_1^2(m_r,\tilde m_r)\,dr.
$$
The mixture obeys the same bound by convexity. Picard iteration thus converges uniformly by the factorial bound, with unique limit. Inputs with the same past give identical outputs through that time.

More generally compare two such systems. On the first system's laws let the time integral of the mean squared drift change at its own measure input when switching scripts be $e_g$ for group $g$. Apply (6) in the direction of this first system and split the change of drift into the script change and the Lipschitz measure change. Thus
$$
 \sup_{t\le T} W_1^2(m_t,\tilde m_t)\le C\sum_g\lambda_g e_g,           \tag{7}
$$
by Gronwall. For each group the path entropy is at most $C(e_g+\sum_j\lambda_j e_j)$. The same proof works if the first system has just one group repeated as identical copies. For an individual faced with exogenous paths, no Gronwall is needed. At the same feedback and signal, changing just the measure input costs at most $C\sup_t W_1(m_t,\tilde m_t)$ in expected payoff. The conclusion follows by (6), bounded payoffs and uniform Lipschitz dependence on the measure. These estimates integrate over random inputs, with no need for sample path continuity of a feedback. A change of bounded drifts and rewards on sets of total time length $r$ alone costs at most $C(\sqrt r+r)$.

For any script the mean of the translated state differs from its initial mean by at most $T\|b\|_\infty$. Two flow laws over the same $Z$ from such scripts have a uniformly bounded pathwise flow distance, using the coupling bound by first moments after subtracting $Z$. This permits discarding events of small probability in comparisons of reference flows.

## 7. A finite signal experiment

Fix a weak equilibrium, with (5) in the case of Theorem 4. We first construct a sequence of **auxiliary** games with an exogenous, finitely branching signal in addition to the common noise. In such a game the representative player observes the public path $Z$ to date and the successive symbols revealed so far. The reference controls on $[s,T]$ use only symbols, time and current own state. The reference population law, conditional on the common path and symbols, is determined by the common-script equation of §6. An alternative player takes that law as given.

For each accuracy $\eta>0$ there is such an experiment in which

1. the flow law is within $\eta$ of the target, and the reference payoff is within $\eta$ of its equilibrium payoff,
2. the best alternative improves by at most $\eta$, and
3. symbols are generated at finitely many strictly interior deterministic times. Each transition probability depends only on previous symbols and on finite quantizations of $Z$ at finitely many times between $s$ and the current time, inclusive. All comparisons needed for these quantizations can use rectangular cells with null boundary probability in the appropriate marginal. When $Z=0$ no comparisons are needed.

The errors below can be chosen smaller than any fixed fractions of $\eta$. We give the construction, including how the observations made available to a deviating player are handled.

### Approximate the reduced feedback

Use the reduced feedback of §6 on $[s,T]$. Approximate it by finite-action functions constant on finitely many time intervals, on state boxes, and on events given by finitely many quantized samples of the reduced public path up to the **left** endpoint of the interval. The first interval may be taken independent of the public path by discarding a short initial interval. The samples need not be at active times. We require small integrated squared drift and absolute reward error at the original inputs, under $dt\,m_t(dx)$ averaged over the signal.

For details, use successively refined deterministic grids on $[s,T]$. Off time endpoints, samples through the grid point just below the time generate the full stopped path in the limit, by continuity. Include $s$ as a sample. Finite increasing Borel partitions generating the respective spaces suffice. Time and state boxes can use countable generating families and finite truncation. On the finite measure above, simple functions from this increasing collection approximate bounded measurable functions in $L^1$. First discretize the compact action space by finer nets, then approximate the events for each action. This gives convergence in measure of actions, and the required errors by continuity and boundedness. State boxes can have hyperplane boundaries. The translated laws at positive times are absolutely continuous by equivalence to Brownian motion with the same initial law.

We may shift each announcement and its associated change of script a little to the right, so that the announcement is strictly after $s$ and, in Theorem 4, is at an active time. Keep the same sampled events. The error from this change is bounded by a constant times the total length of the shifts. Use the same finite grid of announcement times for all branches, padding by deterministic symbols. Absorb all history information required by the reference scripts into a sequence $D_1,\ldots,D_J$ of symbols, each measurable from the reduced signal through its announcement. There need be no announcement at $T$. Before $s$ the population is free and plays an immediate maximizer.

For now draw $(Z,D)$ from the original weak law. The reference conditional flow $\hat m$ driven by these scripts satisfies
$$
 \mathbb E\sup_{t\le T}W_1^2(\hat m_t,m_t)\longrightarrow0
$$
along the approximation, by (7). The pre-$s$ flow is unchanged. The reference payoff converges by the group entropy bound and the integrated reward error. Any competing semi-Markov rule for $(Z,D)$ is admissible in the original equilibrium by composition. Its expected payoff changes uniformly little by the exogenous comparison in §6. Thus the claimed optimality holds at this stage of the construction. Observing $Z$ in addition to the symbols causes no difficulty because the original player already observes $B$.

### Replace the law of the symbols

At each announcement time $u$, disintegrate the conditional probability vector for the next symbol given previous symbols and the whole $Z$ path. It has a version depending only on $Z$ through $u$, by the Brownian increment property in the original filtration. In Theorem 4 the pre-$s$ bridge can be removed from these arguments by (5), since the symbols use only reduced history. Thus only $Z$ on $[s,u]$ is needed. Approximate the vector in expected total variation by its conditional expectations given previous symbols and increasingly fine finite quantizations of finitely many samples of this segment. Continuity of paths and martingale convergence give the approximation. In Theorem 4 the positive-time sample locations strictly after $s$ may all be taken active, by density. Rectangular grids can avoid atoms on their boundaries, including for deterministic coordinates. Define arbitrary probability vectors at unused inputs.

Draw symbols by these new transitions with fresh independent uniforms. At fixed $Z$, couple sequentially while the prefixes agree. The probability of a discrepancy is at most the sum of expected one-step total variation errors, evaluated on the original prefixes. This proves arbitrarily small total variation change of the joint law of $(Z,D)$. On matching inputs the deterministic reference law and the conditional expected payoff for **any** given alternative rule are unchanged. Use bounded payoffs and the common-path bound after (7) for the remaining inputs. By §6 a semi-Markov competitor suffices in this finite experiment. This completes the construction.

For the proof of sufficiency it is now enough to implement these experiments, up to arbitrary additional error. The actual profile in the finite game will receive neither $Z$ nor the symbols as inputs.

## 8. Two distinguishable groups remain distinguishable

This step explains how to keep a symbol in the current population even when the overall measure returns close to a previous value. We compare two groups of positive proportions. Fix the common path and all branch choices. Once both groups follow the same script, both have the same drift **field** since they see the same overall measure. Equal laws therefore stay equal. We need the reverse implication as well.

**Lemma 5 (persistence).** For an invertible constant idiosyncratic diffusion and a common bounded Borel drift field, two different laws at time $r$ remain different at every later finite time. The same continuous additive translation may be present in both equations.

Subtract the translation and make a linear change of variables so the diffusion generator is $\Delta$. It suffices to prove the assertion on times strictly after $r$. Let $w$ be the difference of the densities, with drift field $u$. On time intervals away from $r$ the densities have bounded $L^2$ norm. Indeed the law is obtained by weighting the free process by a likelihood with bounded second moment. Testing against $L^2$ functions and using the bounded free density gives the claim. The forward equation is
$$
 \partial_t w=\Delta w-\operatorname{div}(u w).
$$
Put $A=I-\Delta$ on $L^2(\mathbb R^d)$ and $y=A^{-1/2}w$. Then
$$
 y'=-Ay+F,\qquad
 F=y-A^{-1/2}\operatorname{div}(uw),\qquad
 \|F\|_2\le C\|A^{1/2}y\|_2.
$$
The bound follows from the Fourier multipliers. On a closed time interval starting after $r$, $y$ is continuous in the form norm, with $Ay,y'$ square integrable in time. For example start at an earlier positive elapsed time with $w\in L^2$, truncate frequencies and differentiate $\|A^{1/2}y\|^2$. Its derivative is at most $-\|Ay\|^2+\|F\|^2$. The same estimate on frequency tails gives uniform convergence in form norm and convergence of $Ay,y'$ in space-time $L^2$. Weak continuity of the original measures identifies this version at every time.

While $y$ is nonzero, write $R=\|A^{1/2}y\|^2/\|y\|^2\ge1$. Differentiation almost everywhere gives
$$
 R'=\frac{-2\|(A-R)y\|^2+2\langle(A-R)y,F\rangle}{\|y\|^2}
     \le C R,\qquad
 (\log\|y\|^2)'\ge -2R-2C\sqrt R.
$$
These identities hold by the same truncation, or the energy identities for the form norm and ordinary norm. From any nonzero starting value at positive elapsed time, $R$ stays bounded up to a putative first zero and the log norm is bounded below, a contradiction. If the two starting laws differ they still differ at some arbitrarily small positive elapsed times by weak continuity. This proves the lemma. It also proves that the distance of two distinct groups in any metric for weak convergence is bounded away from zero on each compact time interval starting when they are distinct and continuing under a common drift field.

### Creating a distinction

We use a pair of groups which up to a chosen time $u>0$ have always been given the same action rule. Each group has a conditional law with full support at $u$, by Girsanov. Suppose the drift at $u$ and the current mixture $m_u$ differs for two actions $a,a'$ somewhere. Choose a bounded open ball $O$ on which the difference has strictly positive scalar product with a vector $v$, bounded away from zero on its closure, interchanging actions if needed. On $[u,u+w)$ give both groups action $a$ except that the second group uses $a'$ inside $O$. For sufficiently small $w>0$ the two laws at $u+w$ are different.

To see this, translate states by $-(Z_t-Z_u)$ on this interval. Test the two forward equations with a smooth compactly supported function of gradient $v$ near the closed ball. At $u$ all the contributions from the common drift and diffusion cancel. The right derivative of the difference of the test integrals is
$$
 \int_O v\cdot[b(u,x,m_u,a')-b(u,x,m_u,a)]\,m^{\rm pair}_u(dx)>0,      \tag{8}
$$
where $m^{\rm pair}_u$ is their shared initial law. For the right limit use continuity of the mixture, of the common path and of the fixed-action coefficients. The ball boundary has zero mass. This calculation is valid also for simultaneous writes in different pairs. It does not require differentiating $Z$. With the same scripts for the pair after this interval the distinction persists by Lemma 5.

A **record** with finitely many possible values uses disjoint fresh pairs. During the write for value $c$, use the differing action on the designated pairs for $c$ alone. For every other value the two members of its pairs receive identical rules. To read a record at a later time, compare the two group empirical measures in each pair, for instance in bounded Lipschitz distance. In the conditional limit one looks for a positive distance, and at finite $N$ one uses a fixed small threshold. Use a fixed default if no unique value is detected. There is no requirement to compare an empirical law with a distribution conditional on a known common path. Old pairs always receive matching rules at all later times, including during later writes. Thus it suffices for at least one pair for the written value to have a strict gap. Each possible record and each candidate test can be allocated in advance. The number is finite at any fixed accuracy. Give all these groups positive proportions, for example equal ones, rounding group sizes at finite $N$.

## 9. Arranging the records without common noise

Fix one experiment from §7. In this section $Z=0$. The finite sequence of symbols has a known distribution. The following delayed experiment has no more predictive information than the original. We first describe it with perfect access to the delayed symbols. Section 12 removes that access.

Consider each time interval between successive announcements, including the final interval up to $T$. At its start there may be a list of symbols that were due but have not been generated yet. Include the new announcement in that list. From the last recorded history there are finitely many possible lists with known conditional probabilities. Future lists need not be drawn yet. The conditional laws of every group and their mixture at this time are deterministic given the recorded history.

Starting from those laws evolve with one fixed fallback action. On this fallback path ask if, at an interior time, there exist some state and two actions giving different drifts at the current mixture. The set of such times is relatively open by continuity. Until its infimum the drift is independent of action at every state along this path, apart from immaterial endpoints. Therefore one may use a Borel immediate maximizer of reward for the fallback mixture and still obtain exactly that path, by uniqueness in §6. If no such time exists, do this for the whole interval and carry the pending list forward. Unrevealed symbols at the end can be ignored.

Otherwise choose a time $u$ in the open set arbitrarily close to its infimum from above. Use the immediate maximizer on the passive part and the fallback action up to $u$. At $u$ generate the entire pending list in a single draw with the specified conditional probabilities. Store this finite value using the pairs of §8. After a short write, use the original script for this history until the next announcement. There is no dependence on unrevealed symbols in this prescription. Repeat it on the finite tree of possibilities. If there are no pending symbols one may simply use the known script. All times and tests can be planned in advance, conditional on **recorded** histories. The duration of every wait *after* activity begins and the duration of every write can be made arbitrarily small. The branching depth is bounded by the number of original announcements. Reserve groups for every possible interval and list before making the timing choices. In the absence of common noise one pair per value suffices. Each draw has a strictly positive interval immediately before it since $u$ is interior. This will allow a much shorter preparation interval for the random draw.

Couple the delayed ideal experiment to the early experiment by revealing the early symbols in batches. On a fixed early leaf the nominal group scripts in the delay construction differ from the replicated original script only

* on passive parts, where changing the script at the **delayed** mixture changes no drift and weakly increases running reward at each state, and
* on the short active waits and writes.

Use (7) with the delayed system first. The flows on coupled leaves are close, and the expected reward to **each** group is at least the original reward minus a vanishing error. Indeed keep the delayed paths first, replace actions by the original ones in the payoff (which can only lower the reward on passive parts), and use the path entropy and measure comparisons for those original actions. An individual alternative seeing delayed symbols can be run in the early experiment, ignoring the extra information. Its payoff changes uniformly little by §6. The scripts and the times of future observations in the delayed experiment may depend on the recorded past. They give no information about the pending list. This proves the approximation and incentive claims for the delayed experiment. There are finitely many deterministic schedules. In each one the records actually written have strictly positive minimum separation through the end, by §8.

## 10. Observing the common displacement through the population

Now assume the conditions of Theorem 4 and fix the experiment in §7. A new issue is that the common displacement is visible in the auxiliary game but is absent from finite players' observations. The current mean confounds drift and common displacement. We construct a finite sequence of additional records that separates them to the accuracy needed by the finite probability tables.

All auxiliary reference populations below have finitely many groups. Conditional on a common path and previous records, the conditional group laws through the next record are calculated with fixed scripts. Denote the mixture by $M_t$, its vector mean by $\bar M_t$ and its groups by $M^g_t$. The exact identity is
$$
 \bar M_t=\bar\lambda+Z_t+\int_s^t D_r\,dr,\qquad
 D_r=\sum_g\lambda_g\int b(r,x,M_r,a^g_r(x))\,M^g_r(dx),\quad t\ge s . \tag{9}
$$
The formula is a pathwise calculation for the population with prescribed records. The actual empirical mean will only be substituted after a stability argument.

### Finite measurements

Choose a fine deterministic mesh in $(s,T)$ of active times that includes every announcement and every required sample after $s$. It need extend only through the last announcement. Include $s$ as the starting endpoint. Write $r_j$ for the successive positive elapsed mesh times. At each $r_j$ measure
$$
 \bar M_{r_j},\qquad
 D^-_j=\int b(r_j,x,M_{r_j},a^-_j(x))\,M_{r_j}(dx),                   \tag{10}
$$
where $a^-_j$ is the common reference script on the preceding interval, ignoring the short periods used for writing. Use one-sided values of the finite box rule of §7. Between $s$ and the first announcement there is such a rule independent of the symbols. Any additional time cuts of the reference rule may be included as announcements with trivial symbols and shifted as in §7. Before $s$ no observation or record is needed. At time $s$ the action ceases to be necessarily passive but $Z_s$ itself can be estimated by $\bar M_{r_1}-\bar\lambda$ by taking $r_1$ close to $s$. When $s=0$ use zero exactly.

Quantize each coordinate in (10) on bounded ranges with arbitrarily small mesh and overflow cells. Use the accumulated right-endpoint sum of the second measurements, with the actual interval lengths, in place of the integral in (9). Thus we have an estimate of $Z_{r_j}$ from the records through $r_j$. At that time compute all requested coarse quantizations from these estimates. If an announcement is due, use the corresponding probability table and a fresh draw. Store the fine measurements and any new symbol together as a single finite record. The nominal reference action away from writes depends only on the already selected symbols of §7. At a write use the rules of §8. Once the mesh times and finite alphabet sizes have been fixed this is a finite procedure on any history, with arbitrary fixed defaults on unused histories.

### Accuracy uniform in the records

Here are details ensuring the measurement choices can be made in the stated order. Restrict $Z$ to a compact subset of continuous paths of probability at least $1-\delta$ for arbitrarily small $\delta$. All the conditional laws for bounded scripts have uniformly bounded second moments there, and are uniformly equicontinuous in $W_1$ by coupling a process to itself at successive times. Bounds depend only on the model and the common path modulus. All possible mixtures lie in a fixed compact set of $\mathcal P_1$ after taking closure. Means therefore fit in fixed ranges. The drift is bounded as well.

Away from an arbitrarily short initial time interval the laws give uniformly small mass to sufficiently thin strips about the finitely many state-box boundaries. Indeed under a translated free diffusion a coordinate has a density bounded by a constant times the inverse square root of elapsed time from zero, including for arbitrary initial law. Under bounded drift, Cauchy and the bounded second moment of the likelihood give a constant times the square root of the free strip probability. These estimates are uniform over the fixed common paths and scripts. Consequently the functional
$$
 (r,M)\longmapsto \int b(r,x,M,a(x))\,M(dx)
$$
for any one of the finite box rules is uniformly continuous on the corresponding time and law sets away from zero. For a direct proof restrict $x$ to a large ball using the moment bound, use a Wasserstein coupling, and discard thin strips and pairs whose separation exceeds the strip width. On the remaining pairs use uniform continuity on compact sets. At a single positive mesh time the functional is continuous also for arbitrary $W_1$-converging approximations to the law, by zero boundary mass.

It follows that the approximation of the integral in (9) by (10) is uniformly accurate for a sufficiently fine mesh and sufficiently short total duration of the writes. During the writes themselves one loses at most twice the drift bound times their total duration, since the common box rule gives the integrand of (9) everywhere else. The first short interval near zero can also be charged by duration. The integral error from quantizing drift coordinates is bounded by time times the quantization error. The estimate at $s$ uses continuity of $Z$ and bounded drift. None of these choices requires a bound on how rapidly a recorded symbol might change if the observations changed.

Choose a small tolerance so that, except with probability at most $\delta$, all the **true** coarse sample coordinates of $Z$ are farther than twice that tolerance from all their relevant grid boundaries. This is possible by the finite null-boundary choices of §7. Make all the reconstruction errors smaller than the tolerance on the compact set. Then all probability tables queried by the reference construction are correct there away from that exceptional event, for **every** possible previous record history. This statement concerns the coarse inputs to the tables. Fine measurements themselves will require a separate margin for the finite system.

### Writing the measurements, including simultaneous tests

For each mesh time the compact set of possible mixtures just used admits a finite list of tests $(O,v,a,a')$ as in (8), with at least one successful test available for every mixture. Indeed a strict difference holds on a small closed ball and in a measure neighborhood by continuity and activity at that time. Take a finite subcover. For **each** possible record value allocate one fresh pair per test. Perform all the tests for the selected value in parallel. The members of every unselected pair get identical rules. There is no need to decide which test has succeeded. This explains why the full-support property is needed, even for very small groups.

Give the fine grids enough room to vary their offsets while keeping the accuracy and number of symbols fixed, for example by adding spare cells at both ends of the stated ranges. Fix the groups now. Proceed in chronological order. For every fixed earlier script history, the mixture at the current measurement depends only on previous write lengths and the common path. Choose offsets for (10) so that, for **all** those finitely many histories, fine measurements have zero probability of lying on any boundary. This is possible by avoiding countably many atoms. It gives positive margins outside events of arbitrarily small probability, uniformly over those histories. Then choose this write length positive and sufficiently small. Conditional on any earlier history interpreted as a prescribed script and on a common path in the compact set, the derivative argument (8) applies to at least one test for each possible selected value. Thus as the length decreases to zero the probability that any prescribed history and value lack a separation just after writing goes to zero on this set. The laws used up to the end of this write do not depend on the lengths of later writes. Finite unions and bounded convergence justify the choice. The length can also be made small enough that the measurements, if evaluated repeatedly with the **same** time and box rule as at the scheduled instant but with the then current mixture, stay strictly within the chosen cells. This follows from the modulus and continuity in §10. We can impose any further upper bound on length, in particular for the randomization in §12.

After all lengths have been fixed, Lemma 5 applies for each common path and full prescribed schedule on which the writes succeeded. Take the maximum over the test distances for each selected value, then the minimum over the time from just after its write through the horizon. This is positive. Use a finite minimum over histories and records. Thus a fixed positive detection threshold, less than a third of that minimum outside a further event of arbitrarily small probability, suffices. All unselected pairs have distance zero. This argument takes a probability quantile **after** writing. It requires no uniform backward stability estimate for a heat equation.

We have described an ideal experiment whose symbols are drawn according to probability tables calculated from the conditional, noise-dependent population measurements. The extra records in this experiment are deterministic from the common history and previous symbols. Give the representative player the common history and the symbol history as in §7. Except for arbitrarily small probability, the symbols agree with those in §7 when drawn with the same uniforms. For fixed matching symbols, (7) and the payoff comparisons show that the brief writes have arbitrarily small cost to every group, and the resulting measure change costs uniformly little to any alternative. In comparing alternatives the fine records can be reconstructed as functions of the common path and previous symbols even in the original auxiliary experiment, using the measurement algorithm on the prescribed history. Thus the extra records give no advantage. Before $s$ use immediate maximization at the actual empirical measure in the finite game. The drift vanishes, and the error in payoff relative to the conditional immediate maximum is bounded by the Lipschitz measure error. This requires no observation of the common path.

For both §§9 and 10 the ideal experiment now has a finite tree of records, with writing rules at predetermined times given previous records. Only at the beginning of a write does it need a fresh draw. In §10 the fine measurement comes first and determines which table is used. Any other information in a record is deterministic given the common past and the earlier records. The plan without common noise can have different write times on different branches. Each possible schedule is still one of finitely many time and group scripts.

## 11. Tracking a prescribed schedule at finite population

This estimate is for a fixed, deterministic script history, including the assigned groups and all writing actions. For the moment force the whole schedule on the finite players even if its records would have been different. With $Z$ fixed let $M^g$ and $M$ be the reference conditional laws of §6 for this schedule. Let $L^{N,g}$ be the empirical flow in group $g$. Then
$$
 \sup_{i,\beta}
 \mathbb E\max_g\sup_{t\le T} W_1^2(L^{N,g}_t,M^g_t)
       \longrightarrow 0.                                           \tag{11}
$$
Here player $i$ may replace the script by **any** bounded admissible unilateral rule $\beta$. The same holds with no deviation. We give details to avoid assuming Lipschitz state feedback or independence after selecting a branch.

Condition on the common path and work in translated coordinates. For a fixed schedule and no deviation let $Q$ be the product law of players run against the deterministic reference mixture. Let $P$ be their interacting law, allowing one deviation. The initial iid law is unchanged. By (6) on the full vector, through time $t$,
$$
 \frac{D_t(P\Vert Q)}{N}
 \le C/N+C\int_0^t\mathbb E_P W_1^2(m^N_r,M_r)\,dr.                   \tag{12}
$$
The exceptional player contributes at most a constant before division. For all other players the action scripts agree as functions on the same coordinate path, and the drift is Lipschitz in the population measure. Conditional laws here can be computed by the drift likelihood given the common path. This follows by starting with free paths independent of the common noise after translation. For each fixed common path the bounded, causal likelihood is a martingale in the idiosyncratic paths with mean one. Conditioning on the initial vector gives the same formula. This covers feedback deviations on paths.

Let $R_t=\max_g\sup_{r\le t} W_1(L^{N,g}_r,M^g_r)$ and $\zeta_t=\mathbb E_Q[R_t\mid X_0^1,\ldots,X_0^N]$, with $Z$ still fixed. For some $c>0$ independent of $N,t,Z$ (depending on the fixed group sizes as proportions), for all large $N$,
$$
 \mathbb E_Q\big[\exp(cN(R_t-\zeta_t)^2)\mid X_0^1,\ldots,X_0^N\big]\le C .           \tag{13}
$$
Indeed conditioning leaves independent paths. Reveal them successively. Changing path $i$ changes $R_t$ by at most its sup distance from the replacement divided by its group size. The centered increment of the conditional expectation martingale therefore has, given the past, sub-Gaussian scale $C/N$. To verify this, compare the conditional expectation as a function of that path to its value on the constant translated path at the fixed starting point. The absolute difference is bounded by $C/N$ times one plus the supremum of an idiosyncratic Brownian motion in norm, using bounded drift. This has a Gaussian tail uniformly in the starting point. Centering preserves such a bound with changed constants. The conditional exponential moment of a centered variable with this tail is at most $\exp(C\theta^2/N^2)$ at argument $\theta$, by integrating the tail or expanding from second order for $|\theta|\le N$ and completing the square otherwise. Multiply over the $N$ increments, use the exponential Markov bound and integrate the resulting two-sided Gaussian tail to get (13).

The entropy inequality applied to (13), integrated over the identical initial law, yields
$$
 \mathbb E_P R_t^2\le 2\mathbb E_Q R_T^2+C/N+C D_t(P\Vert Q)/N .       \tag{14}
$$
At fixed $Z$ the first term tends to zero by the iid law of large numbers in each group on continuous path space. The supremum of the distances between time marginals is bounded by the Wasserstein distance of path laws with the sup metric. The translated paths have uniformly bounded $p'$ moments, so the convergence is also in squared mean. Rounding the proportions changes the mixture by $O(1/N)$ in $W_1$ at the reference laws, by their uniformly bounded translated first moments. Thus $W_1(m^N_r,M_r)\le R_r+C/N$. Apply Gronwall to (12)–(14) and integrate over common paths. The estimates are uniform over the deviator and the rule and give (11). The constants in this step need not be uniform over refinements of the finite experiment.

### Switching from prescribed to observed records

Here is a useful stopped version of the argument. In the actual population define **intended** record choices recursively. At a write use the ideal conditional measurements given the common path and all previously intended choices, and use a number obtained from the actual population at the scheduled instant as the draw. That number is specified in §12. These intended choices are for the proof only. They are adapted to the enlarged filtration with the common path observed progressively. Each reference law through the next write depends just on the prefix.

Stop at the first of the following events, or at the terminal time.

* A group empirical flow departs by at least a small fixed tolerance from its intended reference law in $W_1$.
* The actions prescribed by the observed-record logic would cease to follow the intended script, due to a threshold or randomization failure.

One may use closed guard bands for all tests and include the first time the continuously monitored distances or random phase reach these bands. For a particularly simple version, use the structural good event in §10 only after the stopped estimate: stop on empirical departure, on a phase near a boundary at the write start, on excessive phase movement, or when an observed discrete decision differs from the intended one. At a first mismatch the integral equations up to that time are still unchanged. Detection uses group distances continuous in time. The repeated measurements of (10) at finite $N$ may use continuous approximants as described next.

For the latter measurements replace each box rule in the drift integral by continuous interpolation of its **drift values** in thin strips about the boundaries, with nonnegative weights adding to one. This only changes the computation of the stored measurement. Actions still use the original action space. Such interpolation can be obtained by convolving the indicators of the finite partition with a compactly supported smooth probability density. The integrated interpolated quantity is continuous in the empirical measure in $W_1$. By the strip bound of §10, after excluding arbitrarily small probability, it is within any specified fraction of the fine-grid margins at the reference laws during a write. Take the strips sufficiently narrow after the fine margins have been chosen. The group tolerance can now be taken so small that all threshold decisions are reliable under this tolerance, on the good common paths and away from random phase failures. Use continuity on the compact law sets, the positive gaps and finite unions. The vector mean itself is Lipschitz in $W_1$. In §9 only the pair comparisons are needed. These choices allow closed guard bands strictly inside the margins, so stopping rules can be expressed as first exits on finitely many scheduled intervals.

For each possible completed history, consider the deterministic schedule giving its scripts and keep the same deviating rule. On the event that this schedule is the intended one up to the stopping time, the actual drifts before stopping agree with those of the forced system. The probability of a stopped departure along that prefix is at most the probability of departure in the forced system. To see this precisely, condition on the common path, use the free path law as reference and compare the two stopped drift likelihoods. On the prefix event their integrands agree almost everywhere up to stopping. The stochastic integrals agree there too, since the difference has zero quadratic variation there (or use the exponential martingale bound stopped at variation $\epsilon$, then send $\epsilon$ to zero). The prefix and first-departure conditions are measurable at stopping. A prefix may be assigned any fixed completion, and there are finitely many prefixes. Thus by (11) the probability of an empirical departure before or at the first logic failure tends to zero. This argument never conditions a law of large numbers on a rare selected branch.

## 12. Fresh randomness and individual incentives

The last step requires more than convergence in law of the simulated population. No player should be able to bias a future draw or use advance information about it to earn a positive limiting advantage. The following construction uses two labelled coordinates, even though the analysis concerns one possible deviator at a time.

### The actual Markov rule

At any scheduled write instant $u$ needing a random draw, use
$$
 U_u=\{L e^\top(X^1_u-X^2_u)\},                                     \tag{15}
$$
where braces mean fractional part, $e$ is a fixed unit vector, and $L>0$. The labels $1,2$ can be members of any groups. Use successive subintervals of $[0,1)$ with lengths given by the required probability table. In the finite strategy **repeat** the same calculation with the current states at each time of the short write, along with the measurements and table choice if needed. Older records are always read from pairs. At the end of the write, read its new record from its own pairs. For a scheduled write which only stores measurements, no uniform is needed. Read old records in chronological order to determine which operations are due. This is a finite Borel function of the time and the full current vector, including in the delayed construction of §9. Boundaries and inconsistent histories have fixed default rules. Strategies do not retain (15).

Allow an interval $[u-d_u,u)$, called a preparation interval, just before a random write. Intervals do not overlap writes or one another along a branch. In §9 the times are determined by previously recorded choices, including the start time of preparation. In §10 they are fixed. These intervals are only for analysis. The actual strategies continue the prior script. For each draw we may first choose $d_u$ arbitrarily small, then $L=L_u$ sufficiently large, then a sufficiently short write length. In §9 these choices are made as each node is constructed. In §10 the mesh is fixed first and one can fix all preparation intervals with positive space left for the writes. Take the total length along any branch at most $\delta$. Use arbitrarily small probability error allocations over the finite tree. In §9 a bound on its size is available from the original alphabet and number of announcements.

### Repeated evaluation is reliable

Conditional on history at $u-d_u$, ignoring drifts on the interval, the argument of the fractional part is a translated normal of standard deviation $L\sqrt{2d_u}\|\sigma^\top e\|$. The fractional part of a normal of standard deviation $s_0$ has density differing from one by at most $C/s_0$, uniformly in translation. For example compare the sum of its density on the shifted unit grid with the integral, bounding the difference by the integral of the absolute derivative. The same bound with standard deviation at least $L\sqrt{d_u}\|\sigma^\top e\|$ holds even conditional on the private noise increments of **one** player and on the common noise increments, when the two drifts are zero.

Under actual play, including a deviation, the two drifts can be removed during the preparation intervals by Girsanov at total variation cost at most $C\sqrt\delta$, by (6) on the driving Brownian space. The indicators of the intervals are adapted from previous intended histories. With these drifts removed, the conditional normal calculation bounds the probability that (15) is close to any boundary in the finite collection of tables, including zero and one. For any small desired total probability, take narrow guard bands and $L\sqrt{d_u}$ large. Over the subsequent write of length $w$, the change of the unwrapped argument from its value at $u$ is bounded by
$$
 2L\|b\|_\infty w+
 L\sup_{0\le r\le w}|e^\top\sigma(W^1_{u+r}-W^1_u-W^2_{u+r}+W^2_u)|.
$$
The probability of crossing the band can be made arbitrarily small by reducing $w$, since $L$ is now fixed. These conclusions are uniform over unilateral deviations. They also hold if the intended histories and times are determined by previous draws, by conditional estimates on the finite tree.

Define the intended histories of §11 using the raw draws (15). On the good common paths, away from phase failures and before any empirical departure, the logic follows the intended script. The margins in §§8–11 give this by induction, including throughout the writes. Thus with probability as close to one as desired for sufficiently large $N$, all records agree, all nondeviators follow their prescribed groups, and the actual mixture stays uniformly close to the intended reference flow. This holds uniformly in a deviation. The still arbitrary empirical tolerance can be further reduced. In particular the expected integrated squared measure discrepancy can be made arbitrarily small by the uniform $p'>2$ moment bound, removing the common translation. We next relate those intended histories to an exogenous experiment in a way that controls gains.

### An exact uniform for comparison, invisible to the players

Fix a tagged player $i$ who either follows the profile or uses an arbitrary unilateral deviation. On the actual state and common noise path space define a second sequence of records recursively. Compute the population measurements for this sequence using its conditional reference laws and $Z$. When randomness is needed at $u$, use
$$
 \widetilde U_u=G_u(U_u).                                            \tag{16}
$$
Here $G_u$ is the distribution function on $[0,1]$ of the fractional part of a normal, defined by this rule.

* Start with the pre-interval difference $L e^\top(X^1_{u-d_u}-X^2_{u-d_u})$.
* If the tag is one of the two suppliers, add its signed observed increment $L e^\top(X^i_u-X^i_{u-d_u}-Z_u+Z_{u-d_u})$ with the sign from (15), and give the other supplier a fresh centered normal contribution of variance $L^2 d_u\|\sigma^\top e\|^2$.
* For a tag outside the pair use two independent such normal contributions and no observed increment.

This defines a measurable function of the past and current observations on **any** paths. Use the second sequence's own past to determine intervals and tables. The correction is bounded in absolute value by $C/(L\sqrt{d_u})$ for all paths. Take that bound smaller than the guard bands. Consequently the second and intended records coincide on the good event above by induction. Let $\widetilde M$ be the reference mixture for the second sequence, including the writing scripts, without modifying any preparation-interval dynamics in the population calculation. It is adapted and determined by the common path and the records through each time.

### Change of measure for at most three coordinates

On the driving space change measure from the actual $P$ to $Q_i$ so that

* during the second sequence's preparation intervals the tagged player and both suppliers have zero drift,
* at other times the tag's drift uses $\widetilde M$ as measure input. For a follower use the tag's reference group script for the second history at its actual state. For a deviator use its actual chosen action,
* all remaining drifts are unchanged, and the common noise is unchanged.

Before $s$ the drift is zero in Theorem 4. For follower payoff calculations there use an immediate maximizer at the reference input, as justified by the immediate maximum comparison in §10. Use the bounded Girsanov integrands after multiplication of the drift changes by $\sigma^{-1}$ in the corresponding private Brownian directions. The initial law is preserved. Under $Q_i$ the new driving motions are again independent Brownian motions in the full filtration. In the direction from $P$ to $Q_i$, the entropy equals the expected half integrated squared change in these directions under $P$. This is arbitrarily small uniformly over $i$ and the deviation. Indeed preparation intervals cost at most $C\delta$, exceptional histories cost at most a constant times their probability, and otherwise only the tag's measure discrepancy enters, bounded by (11) and the tolerance. Hence total variation is small. Using bounded rewards and measure Lipschitz continuity, we may compute expected tagged payoff under $Q_i$ against $\widetilde M$, with the specified script or deviating action, ignoring rewards on preparation intervals. The resulting error tends to zero with the choices above.

Under $Q_i$, (16) is exactly uniform conditional on the full past at $u-d_u$, on the **entire tagged Brownian increment path** in the interval and on the common increments there. Indeed the subtracted common displacement cancels, and at least one independent supplier increment remains. The normal distribution function on the circle cut at zero is continuous and strictly increasing. Its probability integral transform gives the assertion. This is the reason for using two suppliers. The tag can be either one. In particular the joint law of common path and second records under $Q_i$ is precisely that of the intended **exogenous** experiment of §9 or §10, with conditional reference measurements and fresh uniforms. This follows by successive conditioning, also on branches where no draw is required. We do not condition on a successful empirical read in this conclusion.

### Information during and after the preparations

For clarity, restrict the observation filtration on each preparation interval from its start until just before its end to the full past at the start, together with the tagged Brownian path and $Z$ increments to date. Restore the full filtration at the end. The tag is driftless on this interval and the reward there has been discarded, so no action taken there needs to be retained as an adapted control. Any information it actually acquired there may be used after the interval. The external signal consists of $Z$ and the announced second records, including the history determining future preparation times.

At each time the conditional distribution of the future common and tagged Brownian increments and future records given this filtration has a simple description. Generate independent Brownian increments and use the exogenous transition tables with fresh independent uniforms at the scheduled times. The measurements in those tables are causal in the common path and previous records. To verify the description, between preparations use the Brownian property in the full filtration. For each preparation use the conditional uniform calculation jointly with the increments, then restart from the full past at its end. Inside a preparation condition further on the observed partial increments, using independence of the uniform even from the full tagged and common increments there. An induction over the finitely many remaining nodes proves the assertion for the entire future. The same argument starts at time zero with the tagged initial state independent. In particular future records cannot improve prediction of the tagged Brownian increments, and other observations give no extra prediction of future records given the signal history. This argument uses the modified filtration only for the payoff comparison. It imposes no restriction on what a finite deviator observed.

It follows that the tagged follower under $Q_i$ has the conditional single-player law for the prescribed reference script with zero drift on the preparations. For an alternative, the projection of §6 applies and bounds the payoff by the optimum with those same intervals made free and rewardless. Formally, given the full external signal the tagged Brownian motion stays Brownian in the enlarged comparison filtration, by the conditional description. Conditional action distributions given the signal and current state can use the signal past alone. Use the projection with the modified coefficients, for which (2) is immediate on the preparation intervals. Removing the modifications in the exogenous experiment changes the value and the reference payoff by at most $C(\sqrt\delta+\delta)$ by (6), uniformly over the projected alternative rules. The schedule of preparations is determined by past announcements and time, so projected controls are admissible in the original exogenous experiment as well.

## 13. Passing to the limit and scope

For a fixed desired accuracy choose the experiment in §7 first. In §9 or §10 choose the additional timing and recording errors small enough for the exogenous comparisons. For example take the total length of all short alterations and the total probability of exceptional paths tending to zero. The finite alphabets and tests in §10 can be chosen before the write lengths. In §9 the possible list lengths and depth are bounded before timing decisions. Guard band widths, preparation lengths and frequencies for the draws can be chosen before the corresponding writes. Then choose the positive read thresholds and empirical tolerance. Finally choose $N$ sufficiently large for (11) on the finitely many schedules, also with one deviation. No uniform-in-alphabet population bound is required.

Combining §§6–12, for every fixed $\epsilon>0$ and all large enough $N$ there are Markovian profiles such that each player's payoff is at least the original representative optimum minus $\epsilon$, and the payoff from any unilateral alternative is at most that optimum plus $\epsilon$. These are unconditional expected payoff comparisons at the given initial law, as in (1). The constant errors in the preceding sections can be made smaller than the required fractions by the indicated order of choices. In particular, the small changes of drift in the tagged comparison cost in total variation at most a constant times the square root of the sum of the preparation lengths, the probability of failure and the expected integrated squared measure discrepancy. Eventual smallness of the last term follows from the $p'>2$ bound even on the failure event. These bounds do not single out a negligible subset of players for a weaker incentive requirement.

For the flow-law comparison under the actual profile use one tagged follower in §12. The law of the second reference flow under its comparison measure is exactly that in the exogenous recording experiment. The actual empirical flow under the original measure is close in expected sup $W_1$ distance to the second reference flow on the same space, by successful tracking and the moment bound. The law of that reference flow changes little on replacing the original measure by the comparison measure. Indeed its sup first moment has uniformly bounded $p'$ moment under both, since the common noise retains its law and the drifts are bounded. Use a maximal coupling and Hölder on the disagreement event. The remaining comparisons to the original weak flow were established in §§7–10. This yields the asserted approximation in the Wasserstein metric on flow laws. Diagonalize over accuracies tending to zero, using a profile for every sufficiently large population size at each accuracy. This proves Theorems 3 and 4.

### Limits of the statements

The construction allows roles tied to player indices, measurable thresholds, very small distinctions between groups and accuracies improving arbitrarily slowly. It gives neither a rate nor a method with a useful finite population budget. It does not establish a general converse for symmetric feedbacks of the form $\phi(t,x_i,m^N_t)$, for exact rather than approximate realization, or for degenerate private noise. Theorem 7 below extends (5) to repeated gaps of zero drift. No universal classification for arbitrary failures of drift control is asserted.

The term *equilibrium* here has the ex ante meaning in [Lacker and Le Flem, Definition 2.4](https://arxiv.org/pdf/2107.03273v1#page=8). Information at histories with very small probability can be handled by an error charge. Requiring optimality in every subgame would be a different question. All the theorems are proposed mathematical results. The finite calculations and formal statements check parts of the reasoning. They do not certify the stochastic or limiting arguments. Human review and priority are pending.

## 14. A symmetric quantitative example with late revelation

There is a sharper statement in a specific smooth game. It also addresses the question about a weak equilibrium outside mixtures of strong ones in [Lacker, p. 11](https://arxiv.org/pdf/1808.02745#page=11). The delayed random branch yielding a weak equilibrium outside mixtures is already present in [Lacker, §7.3 and Remark 7.1](https://arxiv.org/pdf/1808.02745#page=48). Here we use smooth bounded data and give a direct, permutation-equivariant finite implementation with quantitative estimates, using a centered quadratic statistic. No groups or additional coordinates are used.

**Theorem 6.** Consider the one-dimensional coordination game of §3 alone, writing $X$ for its state. For a sufficiently large fixed $K$ there is a weak equilibrium law giving zero mass to the set of deterministic strong equilibrium flows. For all sufficiently large $N$, there is a **symmetric** Markovian profile using only the current own state, empirical mean, empirical second moment, time and $N$. Both the maximum unilateral gain and the Wasserstein distance of empirical flow laws to this particular weak law are
$$
 O\!\left((\log N/N)^{1/6}\right).                                   \tag{17}
$$
There is no common Brownian noise in this example. Constants can depend on the fixed game. We use $T=1$, $dX_t=a_t dt+dW_t$, $|a_t|\le K$, zero initial state, running reward $-a^2/2$ and terminal reward $K h(X_1)m_1(h)$ as before. Deviations may again use the full history of states.

### The target flow

Let $\tau=1/2$, $P_t$ be the unit Brownian heat semigroup and $z\in[0,1]$. Put
$$
 \begin{aligned}
 V_\pm(t,x)&=\log P_{1-t}\exp(\pm K z h)(x),\quad t\ge\tau,\\
 A_z(x)&=(V_+(\tau,x)+V_-(\tau,x))/2,\\
 V_0(t,x)&=\log P_{\tau-t}\exp(A_z)(x),\quad t\le\tau.
 \end{aligned}                                                       \tag{18}
$$
Use $v_0=\partial_x V_0$ before $\tau$ and $v_\pm=\partial_x V_\pm$ afterwards according to a fresh fair sign. All three fields are bounded by $K$ and uniformly Lipschitz in $x$ since the terminal exponentials have bounded derivatives and are bounded away from zero. The two post-announcement drifts have strictly opposite signs at every point for $z>0$. Under $v_0$ the law $\nu_z$ at $\tau$ is normal of variance $\tau$ tilted by $e^{A_z}$ and is symmetric. The post-announcement terminal mean on the positive branch is
$$
 R(z)=\int\frac{P_{1-\tau}(h e^{K z h})(x)}
                     {P_{1-\tau}(e^{K z h})(x)}\,\nu_z(dx).
$$
We have $R(0)=0$, $R(1)<1$ and
$$
 R'(0)=K\,\mathbb E\operatorname{Var}(h(W_1)\mid W_\tau).
$$
Indeed $A_z$ is even in $z$ so the derivative of the tilt of $\nu_z$ vanishes there. Differentiation is justified by boundedness. Take $K$ making this derivative greater than one and choose a root $R(z)=z$ in $(0,1)$. By symmetry the other branch has terminal mean $-z$.

Reveal an independent sign at $\tau$ in the underlying filtration. Before $\tau$ the flow does not depend on it. At every strictly later time the sign can be read from the sign of the flow mean since the drifts are strictly signed. Actions at the single time $\tau$ are immaterial. This yields a semi-Markov rule using the flow. The heat verification of §3 and independence of the sign at $\tau$ give optimality, with initial value $V_0(0,0)$. Consistency follows by construction. If either entire branch were a deterministic equilibrium flow, the terminal mean would already be known at time zero. The optimal drift would be the corresponding $v_\pm$ extended back to zero, by the same verification and strict quadratic maximization. Its state mean is strictly signed at every positive time, whereas the constructed mean is zero through $\tau$. Thus neither branch is a strong equilibrium flow.

### The finite profile

Let $C_0$ be a sufficiently large fixed constant and put
$$
 w=C_0\sqrt{\log N/N},\quad L=w^{-1/6},\qquad
 Q_t=N^{-1/2}\left(\sum_j(X^j_t-\bar X_t)^2-(N-1)(t-\tau)\right),
 \quad \bar X_t=N^{-1}\sum_j X^j_t .
$$
Define $d(u)$ to be $+1$ for fractional part less than $1/2$ and $-1$ otherwise. Before $\tau$ use $v_0$. During $[\tau,\tau+w)$ all use $K d(LQ_t)$. After this interval use the feedback $v_+$ or $v_-$ according to the **current** sign of $\bar X_t$, choosing positive at zero. This profile is defined for $w<1-\tau$. The short period of common action translates the population in a direction read from its spread. Translation has no effect on centered spread. The compensator in $Q_t$ removes the leading effect of the independent noises on that statistic.

Fix a tagged player $i$ who may deviate at any time. Define a comparison sign by
$$
 U=\left\{\frac L{\sqrt N}\sum_{j\ne i}(X^j_\tau)^2\right\},\qquad
 D=d(U).                                                            \tag{19}
$$
Before $\tau$ the other players are independent copies of the prescribed diffusion, unaffected by the tag. In particular $D$ is a function only of the other Brownian paths. It is important that $D$ can still be partly predicted from observed states. We bound that predictability next.

## 15. How much can a player learn before the sign is used?

Write $\mathcal F_t$ for the full driving filtration of the finite game, so future Brownian increments are independent of it. On $[0,\tau)$ the opponents' equations are autonomous and strongly well posed. Conditional on $\mathcal F_t$, their terminal coordinates at $\tau$ are independent, with respective densities given by tilting $N(X^j_t,\Delta)$ by $e^{A_z}$, where $\Delta=\tau-t$. This follows from the same heat change of measure as in §3. Each density ratio is bounded above and below by fixed positive constants.

For $Y$ with this tilted law based at $x$ and $Y'$ an independent copy, use
$$
 1-|\mathbb E e^{i\lambda Y^2}|^2
 =\mathbb E[1-\cos(\lambda(Y^2-(Y')^2))].
$$
This is bounded below by a fixed positive constant times the untilted quantity. In the normal case, completing the square gives squared modulus
$$
 (1+4\lambda^2\Delta^2)^{-1/2}
 \exp\!\left(\frac{-4\lambda^2\Delta x^2}{1+4\lambda^2\Delta^2}\right).
$$
If $\Delta\ge1/4$ or $|x|\ge1/4$, the resulting tilted modulus is at most $\exp(-c\min(1,\lambda^2\Delta))$ for some $c>0$. Indeed for $|\lambda|\Delta\ge1$ the prefactor already suffices. Otherwise use the prefactor for large $\Delta$ and the exponential for large $|x|$. When $t>1/4$, the unconditional law at $t$ is a bounded positive tilt of $N(0,t)$ by $e^{V_0(t,\cdot)}$. Thus at each such $t$ at least $cN$ opponents meet the spatial condition except on a set of probability at most $C e^{-cN}$, by independence and a Bernoulli tail bound. No simultaneous assertion over times is needed.

Consequently, except on this set, every nonzero Fourier coefficient of the conditional distribution of $U$ satisfies
$$
 \left|\mathbb E[e^{2\pi i k U}\mid\mathcal F_t]\right|
 \le \exp(-c\min(N,k^2 L^2\Delta)).
$$
Here and below positive $c,C$ can change from line to line. To pass to intervals on the circle, enlarge or shrink the interval by $1/N$ at each end and convolve with the triangular probability density on $[-1/N,1/N]$. Use the constant zero or one where needed. These minorants and majorants cost at most $2/N$ in integral and have nonconstant coefficients bounded by
$C |k|^{-1}\min(1,N^2/k^2)$.
For $L^2\Delta\ge1$, summing against the preceding bound costs at most
$C(e^{-c L^2\Delta}+(1+\log N)e^{-cN})$.
For $L^2\Delta<1$ use the trivial bound. In particular
$$
 \begin{aligned}
 \sup_I |\mathbb P(U\in I)-|I||&\le C/N,\\
 \int_0^\tau \mathbb E|\mathbb E[D\mid\mathcal F_t]|\,dt
 &\le C(N^{-1}+L^{-2}).                                               \tag{20}
 \end{aligned}
$$
The first line takes $t=0$, when $L^2$ grows faster than $\log N$. The supremum is over circular intervals of length $|I|$.

For the moment pay the tag the ideal terminal prize $D K z h(X^i_1)$ in place of the empirical one. After $\tau$ the maximum conditional value with this prize is
$A_z(X^i_\tau)+D F(X^i_\tau)$ with $F=(V_+(\tau,\cdot)-V_-(\tau,\cdot))/2$.
For *any* deviating control the extra value from correlation with $D$ satisfies
$$
 |\mathbb E[D F(X^i_\tau)]|\le C(N^{-1}+L^{-2}).                      \tag{21}
$$
In fact $F$ is odd and Lipschitz. Apply Itô's formula before $\tau$ to $P_{\tau-t} F(X^i_t)$. Its initial value is zero. The stochastic integral against $W^i$ still has expectation zero after multiplication by $D$. To see this, enlarge the filtration at time zero by all opponents' Brownian paths. At each time future increments of $W^i$ are independent of the past jointly with future increments of all those opponents. Thus $W^i$ remains Brownian in the enlarged filtration, in which $D$ is known. The remaining finite variation integral has integrand bounded by $K\|F'\|_\infty$ and adapted to the *original* filtration, so (20) proves (21).

With terminal reward $A_z$ at $\tau$ the optimum up to that time is $V_0(0,0)$ by heat verification. This proves a bound $V_0(0,0)+C(N^{-1}+L^{-2})$ for the ideal payoff of every deviation. The prescribed player attains the pre-announcement optimum. Its ideal payoff loss after $\tau$ relative to the conditional optimum equals
$$
 \tfrac12\mathbb E\int_\tau^1 |a^i_t-v_D(t,X^i_t)|^2\,dt
$$
by completing the square in Itô's formula. We next bound this loss and justify the prize replacement, using estimates uniform in the tag's behavior.

## 16. From centered spread to direction of travel

With probability $1-O(N^{-2})$, the following hold at $\tau$, with fixed sufficiently large constants:
$$
 |X^i_\tau|\le C\sqrt{\log N},\quad
 |\bar X_\tau|\le Kw/8,\quad
 S_\tau:=\sum_j(X^j_\tau-\bar X_\tau)^2\le C_1 N .
$$
For the tag use the bounded drift and the Gaussian tail. For the others use the symmetric tilted normal law, which is sub-Gaussian and has a finite exponential moment of a small multiple of the square. Choose $C_0$ in $w$ large enough. In particular $L Q_\tau$ is within $b_N=C L(\log N)/\sqrt N$ of $U$ modulo one, by subtracting $N\bar X_\tau^2$ and restoring the tag's square. These estimates include the case of a follower.

During the common action interval, stop if $S_t$ reaches $2C_1 N$. In the equation for $Q$ up to that stop, Itô's formula gives
$$
 dQ_t=\frac{2}{\sqrt N}\sum_j(X^j_t-\bar X_t)\,dW^j_t
    +\frac{2}{\sqrt N}(X^i_t-\bar X_t)(a^i_t-Kd(LQ_t))\,dt.
$$
The quadratic variation rate is bounded by $8 C_1$ and the absolute drift by $4K\sqrt{2 C_1}$. A stop before the end would require $Q$ to move by at least $C_1\sqrt N/2$ for large $N$. Thus, conditional on $\mathcal F_\tau$ on the preceding good event, for $0<r\le1$ the probability of a stop or of any displacement of $L Q$ by at least $r$ is at most $\min(1,C L^2 w/r^2)$, by the martingale maximal inequality.

Let $\delta$ be the circular distance of $U$ to $\{0,1/2\}$ and put $r_0=L\sqrt w$. Since $b_N=o(r_0)$, on $\delta>2 r_0$ a wrong reading requires a displacement of at least $\delta/2$. The first line of (20) bounds the probability of $\delta\le s$ by $C(s+N^{-1})$ for every $s>0$. On the shells $2^j r_0<\delta\le 2^{j+1}r_0$, $j\ge1$, multiply this probability bound at the upper endpoint by the conditional error bound $C 2^{-2j}$, valid at the lower endpoint. This proves that the probability of even one wrong reading during the short interval is at most
$$
 C(N^{-2}+r_0+N^{-1})+
 C\sum_{j\ge1}2^{-2j}(2^{j+1}r_0+N^{-1})\le C r_0.                   \tag{22}
$$
Bounding the initial discrepancy and subsequent motion separately by a single deterministic guard radius would give a weaker rate.

The average Brownian increment from $\tau$ has sup norm through time one at most $Kw/8$ except with probability $O(N^{-2})$, by reflection and the choice of $C_0$. With the correct readings, integration over the short interval contributes $DKw$ to the mean up to the tag's correction of at most $2Kw/N$. Subsequently, until the first zero, all prescribed drifts point strictly in direction $D$. The tag can oppose them by at most $K/N$ in the mean over the entire remaining time. The mean therefore has sign $D$ at the end of the short interval and never hits zero on this event. This argument uses the average noise bound over the whole interval and continuity. It does not condition the noises on success.

In particular, for a follower the post-announcement loss in §15 is at most $C(w+r_0)$. To replace the prize, couple with two ideal systems using the same Brownian motions. For each fixed sign $s$ these are $N$ independent copies using $v_0$ up to $\tau$ and $v_s$ from $\tau$ onwards. Write $Y^{j,s}$ for their paths, $m^{N,s}$ for their empirical flows and $m^s$ for their deterministic marginal flows. On success the opponents coincide with both ideal systems before $\tau$, differ from the $D$ system by at most $2Kw$ during the short interval and by at most $Cw$ subsequently by Lipschitz continuity. On every path the difference is bounded by $2K$, even for the deviator, by bounded drift. Thus
$$
 \mathbb E\sup_t W_1(m^N_t,m^{N,D}_t)\le C(w+N^{-1}+r_0).
$$
At the terminal time the expected absolute error of the ideal empirical average of $h$ from $Dz$ is bounded by the **sum** of the fixed-sign errors, at most $2/\sqrt N$. No claim of conditional independence given the comparison sign is needed. Since $h$ is bounded by one and $1$-Lipschitz, the change in expected payoff from replacing either prize by the other is $O(w+N^{-1/2}+r_0)$. Together with (20)–(21) this bounds the maximum gain by $C(w+N^{-1/2}+r_0+L^{-2})$.

For completeness, for each fixed sign,
$$
 \mathbb E\sup_{0\le t\le1} W_1(m_t^{N,s},m_t^s)\le C\sqrt{\log N/N}.
$$
At any fixed time integrate the absolute empirical distribution function error over the line. The expected error at $x$ is bounded by $\sqrt{H(x)(1-H(x))/N}$ for the true distribution function $H$, and the integral is $O(N^{-1/2})$ uniformly by the Gaussian tails with bounded displacement. Fluctuations of the distance above its mean have tail at most $e^{-cN u^2}$ at height $u$. Indeed as a function of the $N$ independent driving paths the distance is $C/\sqrt N$-Lipschitz in the product Cameron–Martin norm by the Lipschitz drift, Gronwall and Cauchy–Schwarz. Equivalently, interpolate the Brownian paths linearly on a dyadic mesh, apply finite Gaussian concentration to the standard normal increments scaled by the square roots of the step lengths and pass to the limit by uniform convergence and integrability. A union bound and integration on an $N^2$-interval grid give the stated order there. The expected maximal within-grid displacement of a single path is $O(\sqrt{\log N}/N)$ by bounded drift, reflection and a union bound. Average that bound for the empirical flow and use it also for the true flow.

Finally compare with $m^D$ using the sum of the two fixed-sign estimates. Its law differs from the target by a weight discrepancy $O(1/N)$ by (20), with bounded distance between the branches. Both claimed bounds now follow from $L\sqrt w=L^{-2}=w^{1/3}$. This proves Theorem 6.

## 17. Repeated interruptions of control

The criterion is not limited to an initial delay. We give a version allowing **arbitrarily many** deterministic gaps of zero drift. This distinguishes the information lost in each gap from the information which can be carried across it.

Let $F$ be the union of $\{0,T\}$ and the closure of the active times of §5 in $[0,T]$. Suppose
$$
 b(t,x,m,a)=0\quad\text{for } t\notin F,\quad\text{for every }x,m,a.     \tag{23}
$$
Write $O$ for the interior of $F$ in $(0,T)$. By continuity $b$ is zero also on the boundary inside $(0,T)$, even if that boundary has positive Lebesgue measure. Active times inside $(0,T)$ lie in $O$ and are dense in $O$. No hypothesis on $f$ in the gaps is added. For each component $I=(a,c)$ of $[0,T]\setminus F$ form the process
$$
 H^I_t= Z_t-Z_a-\frac{t-a}{c-a}(Z_c-Z_a),\qquad a\le t\le c .
$$

**Theorem 7.** Under (1)–(2) and (23), a law in $\mathcal E$ is recoverable by Markovian approximate Nash equilibria if and only if it has a weak equilibrium representation with
$$
 (H^I)_I \quad\text{independent of}\quad ((m_t,Z_t))_{t\in F}.           \tag{24}
$$
This is joint independence of the collection from the trace. Within the collection the bridges are automatically mutually independent. A finite game cannot recover correlations with the omitted bridge shapes merely by increasing its number of labelled states.

For necessity, at any fixed finite list of gaps, condition on all common increments outside their interiors, on their total increments, on initial states and on the private motions. On each chosen gap, only the total common increment is needed to transfer the vector from one endpoint to the other. On the intervening intervals the Markov equations can be solved from the vector at the left endpoint with the indicated noises. For example, the bounded Borel finite drift and the nondegenerate constant covariance give strong solvability, using the combined Brownian driver and pathwise uniqueness. The omitted bridges are independent of all these inputs. Hence the trace of the empirical flow together with the common trace is independent of the listed bridges for every $N$. Pass to a joint subsequential limit as in §5. Countably many components give (24) by finite-dimensional tests.

For sufficiency we give the changes to §§6–13. The case $O=\varnothing$ is just free dynamics, with an immediate maximizer at the empirical measure. Assume otherwise. Retain the entire past of $Z$ for **alternatives**. For the reference rule on $O$, project onto the trace of $(m,Z)$ on $F$ through the current time. The left derivative calculation in §6 is unchanged at almost every time of $O$, since each such point has a whole interval to its left in $F$. At almost every remaining time the translated forward equation is the free heat equation at that time and needs no projected action. Uniqueness for the full forward equation, with the original signal frozen, applies across the whole time interval. Use immediate reward maximization off $O$. The exogenous comparison and optimality argument of §6 consequently hold. In particular it is unnecessary to predict a missing bridge from endpoint observations.

Choose a countable set $D$ of active interior times dense in $O$. Every point of $F$ except possibly $0,T$ is in its closure. On $O$ the earlier trace, including the current value by a limit, is determined by the earlier samples on $D$ and the deterministic initial data. In §7 use increasingly many such cuts and samples, with an announcement at the cut itself, relevant to the following open time interval. For $dt$-almost every $t\in O$ the union of these time partitions separates $t$ from all other times and the samples strictly before it generate the stopped trace. More explicitly, on $O$ one can recover $t$ as the supremum of cuts below it and recover each earlier sample on $D$ together with its time. Thus the simple-function approximation on $O$ follows as before. The finite box rule may be extended unchanged across passive portions **for calculating drifts**. On those portions replace actions by immediate maximizers in both the reference and finite games, at the respective current measures. In follower payoff estimates compare the maxima, which have the same Lipschitz bound as the payoffs. This replacement makes no change to a state law or to any information available in a future state. It covers the boundary of $F$ as well as open gaps.

At an announcement $u\in D$, the conditional law of the next symbol given the previous symbols and $Z$ depends just on the past trace of $Z$. Indeed the past decomposes into that trace and the bridges of completed gaps, and future increments of $Z$ are independent of the joint past. By (24) the completed bridges are independent jointly of the symbols through $u$ and the entire trace. In this argument all original symbols were made functions of the trace. Approximate the probabilities using samples on $D$ through $u$, including $u$ itself, as in §7. The identity of the full conditional measure in a passive gap is not being inferred from just the trace. In the reference experiment the actual common increments still drive the population, as required for payoffs assessed there.

To implement these tables, it remains to justify the integration of the drift in (9) without placing any record in a gap. Use $s=0$. Up to the last required observation, exhaust $O$ in Lebesgue measure by finitely many disjoint compact intervals within $O$ with endpoints in $D$, adding all required samples and cuts to the mesh. For clarity, truncate $O$ at the last observation, which itself belongs to $D$. Retain sufficiently many interval components and trim them at interior points of $D$ as little as needed, keeping the last endpoint if present and splitting at the finitely many required times. Refine the retained intervals with a fine mesh in $D$. On them use the right-endpoint sums from §10, with a separate summand for each retained subinterval. Assign zero integral to discarded portions. The error there is bounded by the drift bound times the discarded length **inside** $O$, since the integrand is zero elsewhere. The other errors are exactly the uniform mesh, quantization and short writing errors in §10. No single summand need span a long gap. At a scheduled time which is not a right endpoint, measure the mean and record the information needed to date, with no drift summand for any omitted interval. All these measurements and the simultaneous tests now take place at active times, with positive room for each of finitely many preparations and writes. Choose these short intervals within $O$. If no observation is needed this entire measurement step can be skipped.

The remaining estimates in §§10–13 are unchanged. In particular, the same group distinction persists through an arbitrary unobserved gap by Lemma 5, while the within-gap Brownian bridge is never needed for the tables. In the forced schedules the zero drift on the passive set is prescribed independently of the possibly measure-dependent immediate maximizer. The conditional payoff comparison there uses the maximum for the follower and the actual action for a deviator. This proves sufficiency.

Condition (23) is substantive. A passive interval with uncontrolled state-dependent drift can imprint the common path on the shape of the distribution. Likewise a drift may be controllable only at special measures. We do not give a complete criterion for these general cases. Theorem 7 does include arbitrary smooth scalar time gates multiplying an everywhere effective drift control, with zero drift when the gate is closed.

## 18. Relation to earlier work

The [open-loop characterization of Lacker](https://arxiv.org/abs/1408.2708) includes the converse in its information structure. [Lacker's closed-loop work, §§2.4 and 7](https://arxiv.org/pdf/1808.02745#page=9) proves a Markovian converse for strong equilibria under its hypotheses and discusses weak equilibria outside mixtures, as well as limits with random branch selection. [Lacker and Le Flem](https://arxiv.org/pdf/2107.03273v1#page=10) allow the players an extra signal for their converse. [Djete's 2021 preprint](https://arxiv.org/pdf/2108.02992#page=6) obtains a closed-loop converse in a framework allowing past paths. These differences in the finite information determine which conclusions can be compared. For another setting in which the convergence of equilibria poses selection issues, see the [optimal stopping case study](https://arxiv.org/abs/1806.00817).

[Djete (2026), Theorem 2.17 and Remark 2.18](https://arxiv.org/pdf/2605.14901v1#page=11) are a more direct precedent. In games with moderate interactions and common noise, the finite strategies already use current labelled states. The theorem starts with a strict solution, makes the average of the Nash errors vanish and matches the limiting average payoff. [Definition 2.2 and Remark 2.3](https://arxiv.org/pdf/2605.14901v1#page=6) use equality in distribution for consistency separately at each time. The [comparison after (3.25)](https://arxiv.org/pdf/2605.14901v1#page=38) likewise holds at each fixed time. These comparisons alone do not specify the law on continuous paths. In §5, for instance, replacing the bridge sign by an independent fair sign preserves the distribution of the random measure at every fixed time. It changes its joint law at three times. Theorems 3, 4 and 7 concern the latter information and require the maximum individual Nash error to vanish.

Selection is possible under other structural assumptions. In a submodular potential model, [Daudin, Jackson and Seeger, Theorem 1.8](https://arxiv.org/pdf/2612.15559#page=8) give quantitative selection of an optimal measure trajectory for suitable initial data, with the stated interpretation for open-loop Nash equilibria when they exist. This differs from both the setting and the negative general quantifiers of §§2–4.

The analytical tools also have precedents. We use [Veretennikov's strong solvability theorem](https://doi.org/10.1070/SM1981v039n03ABEH001522) for bounded drift with additive nondegenerate noise. See [Lacker, Shkolnikov and Zhang](https://arxiv.org/abs/2004.00099) for conditional projection and mimicking in much greater generality. Our simpler forward equation calculations make explicit the information retained at each projection. For entropy arguments in propagation of chaos see [Lacker](https://arxiv.org/abs/1805.04476) and [the quantitative hierarchy](https://arxiv.org/abs/2105.02983). Lemma 5 uses the classical [Agmon–Nirenberg](https://doi.org/10.1002/cpa.3160160204) logarithmic convexity method, applied here in a negative Sobolev norm. The specific proposals concern the rates and nonselection examples, the storage and timing of observations, the resulting converse and obstruction, and the symmetric implementation with a late sign. We make no claim of priority.

## 19. Removing the player's own state from the prize

The first example used self-inclusion. Here is a different mechanism, based on the quadratic variation of the empirical average of a **passive** coordinate. It works with the empirical measure of opponents alone. It also yields a sharp two-sided logarithmic order for a block of the game and a version with uniform curvature in the submitted actions.

**Theorem 8.** The conclusions of Theorem 1 hold both under (1) and in the convention in which the measure argument everywhere excludes the current player ($N\ge2$). We may require either

1. affine drift and strictly convex running cost in the actions, or
2. running cost with action Hessian equal to the identity and smooth nonlinear drift, still satisfying (2).

In either case all coupling terms can be independent of the actions at fixed states and measures. In the explicit example below, for the two-coordinate block alone, the distance to its unique weak equilibrium flow law is $\Theta(1/\sqrt{\log N})$ for **every** exact equilibrium. To obtain multiplicity and the monotonicity violations of the question, we add the independent coordination block of §3. For that product the lower bound is asserted for the constructed exact equilibria.

### A prize from independent fluctuations

Use independent unit Brownian motions, zero initial states, no common noise and $T=1$. Write $X^i$ for a controlled coordinate driven by $W^i$ and $R^i$ for an independent Brownian coordinate with no drift. Write $n=N$ or $n=N-1$ according to the convention, and $m$ for the empirical input to player $i$. Let $\eta$ be smooth, taking values in $[0,1]$, equal to one through time $1/4$ and zero from $1/2$ onwards. Let $\rho$ be a smooth nondecreasing function which is zero through $3/4$ and one by $7/8$. Set
$$
 H_t(x)=P_{1-t}h(x),\qquad k_t(r)=e^{(t-1)/2}\sin r,\qquad
 M_t=m_t(k_t),\qquad B_t^i=m_t((k'_t)^2),\qquad A=\int_0^1\rho(t)\,dt>0 .
$$
Here $m_t$ denotes the empirical input just specified, $k_t$ is tested on $R$ and the prime is a spatial derivative. The quantities $B_t^i$ are scalar statistics in this section. Add the following terms to the running and terminal rewards, respectively:
$$
 -\rho'(t) H_t(X_t^i)M_t^2,\qquad h(X_1^i)M_1^2.                      \tag{25}
$$
There is no population-size-dependent coefficient in the game. Both $H$ and $k$ solve the backward heat equation in their respective variables. All coefficients are smooth and bounded, with bounded derivatives, by the same property of $h$ and $k$. In particular the measure dependence in (25) is through a squared smooth bounded moment.

The drift of $X^i$ will be zero from time $1/2$. The expected contribution of (25), for **any** controls, is exactly
$$
 \frac1n\mathbb E\int_0^1 \rho(t) H_t(X_t^i) B_t^i\,dt.              \tag{26}
$$
Indeed $M$ is a martingale with bracket rate $B_t^i/n$. The bracket between $H_t(X_t^i)$ and $M$ vanishes by orthogonal Brownian directions, even with self-inclusion and with history-dependent effort. Apply Itô to $\rho H M^2$. The term with $\rho'$ cancels in expected reward. This leaves (26).

In the limiting game the passive coordinate is Brownian even conditional on the signal, so its moment of $k_t$ vanishes at every time. The two rewards in (25) vanish separately. In the finite game $0\le B_t^i\le1$ and $\mathbb E B_t^i=e^{t-1}(1+e^{-2t})/2\ge 1/(2e)$. Replacing $X^i_t$ by $W^i_t$ in (26) gives zero by independence and oddness.

### Two specifications of effort

Take $0\le a\le1$. Let $c$ be the explicit cost in §2, or its smooth strictly convex diagonal construction with $c'(u)\le1/2$ on $[0,1]$. The latter is possible by decreasing all bump coefficients as needed. For the first specification put
$$
 dX=\eta(t) a\,dt+dW,\qquad f_{\rm own}=-c(a),\qquad g_{\rm own}=0 .
$$
For the second put $q(a)=(a+a^2)/2$ and $p(u)=u-c(u)$. Take a bounded smooth function $\phi$ with $\phi(0)=0$ and derivative between zero and one, equal to one on $[-2,2]$ and zero off $[-3,3]$. Put
$$
 dX=\eta(t)p(q(a))\,dt+dW,\qquad
 f_{\rm own}=-q(a)-\phi''(X)/2,\qquad g_{\rm own}=\phi(X).
$$
The action Hessian of the own running cost is one, and the drift derivative in $a$ on the initial plateau is at least $1/4$. Since $p$ is strictly increasing and concave, $p^{-1}$ is convex on its range. The cost as a function of drift for positive $\eta$ at drift $d$ is $p^{-1}(d/\eta)$ up to a state term. Thus (2) holds. At $\eta=0$ this follows directly. This second specification does not give uniform curvature as a function of **drift**. Whether one may simultaneously require affine drift and uniform curvature of the effort cost is left open here.

Write $u=a$ in the first case and $u=q(a)$ in the second. The expected own reward is minus the expected integral of $c(u)$ in the first case. In the second, by Itô on $\phi$, it is minus the expected integral of
$$
 u-\phi'(X)\eta(t)p(u)\ \ge\ c(u).
$$
Equality holds in the second case when $\eta=\phi'=1$ or when $u=0$. In both games $0\le X_t-W_t\le\int_0^t u_s ds$. The unique optimum in the limiting block has zero effort almost everywhere, by strict increase of $c$. It gives the deterministic flow of a pair of independent standard Brownian motions.

In the finite block the opponents cannot affect the state variables entering an individual's optimization. The optimal control problem for each player has state consisting of its $X^i$ and the passive coordinates. One may use (26) and the equivalent own rewards just derived. The Hamiltonian is globally Lipschitz in the gradient by bounded drift, with bounded source at gradient zero. The scalar heat argument in §3 applies in this finite dimension, and compactness gives a Borel maximizer. Itô verification holds in the full driving filtration. Choosing these controls simultaneously thus gives an exact Markovian Nash profile.

### A matching lower and upper bound

Let $J_i$ be the finite block value and $U_i=\mathbb E\int_0^1 u^i_t\,dt$ for an optimal control. Take $v\in(0,1]$. For a lower comparison choose $u=v$ for the first quarter until the first exit of $X$ from $(-2,2)$, then zero, also setting $u=0$ after the quarter. The cost in the equivalent problem is at most $c(v)/4$ in either specification. This comparison can use stopping since the Markov optimum dominates every adapted control. The resulting $X^i$ is independent of all the passive coordinates. On the event $\sup_{t\le1}|W^i_t|\le1$, which has a fixed positive probability, the effort continues throughout the quarter, and the displacement at time one is at least $v/8$ since $p(v)\ge v/2$. On the other paths it is still nonnegative. Thus $\mathbb E h(X^i_1)\ge c_1 v$ for some fixed $c_1>0$, using the minimum of $h'$ on $[-2,2]$. At each time in the support of $\rho$, $\mathbb E H_t(X_t^i)=\mathbb E h(X^i_1)$ by the free final motion. With $c_2=c_1 A/(2e)$, (26) gives $J_i\ge c_2 v/n-c(v)/4$.

For an arbitrary optimal control we cannot claim independence from $B_t^i$. Instead subtract $H_t(W^i_t)$ in (26). The subtracted term has zero expectation and the difference is nonnegative by monotonicity. We can now bound $B_t^i$ by one **inside** the integral. Use the free final motion again. Jensen's inequality for expected effort gives the chain
$$
 c_2 v-\frac n4 c(v)
 \ \le\ n J_i\ \le\ A\,\mathbb E h(X_1^i)-n c(U_i)
 \ \le\ A U_i-n c(U_i).                                               \tag{27}
$$
In the last step use the Lipschitz bound and $\mathbb E h(W_1^i)=0$. In particular, with the explicit flat cost take $v=(2\log n)^{-1/2}$ for large $n$. The left side is at least $c_2v/2$. Averaging over $i$ gives the terminal lower bound against the entire limiting set. For the arbitrary modulus in §2, choose the same diagonal indices $N_j$ and require $c(u_j)\le 2c_2u_j/N_j$, by decreasing the bump coefficients if necessary. The same left side is at least $c_2u_j/2$ for either population convention.

For the upper bound return to the explicit cost. Since zero effort earns zero, $n c(U_i)\le A U_i$. For $U_i>0$ the integral over the upper half of the effort interval gives
$$
 \tfrac12 U_i\exp(-4/U_i^2)\le c(U_i),\qquad
 U_i\le \frac{2}{\sqrt{\log(n/(2A))}}
$$
for large $n$. This bound holds also at $U_i=0$. Every exact equilibrium in the isolated block has the optimal individual values by the available Markov best responses. Couple to the population with zero effort by the same noises. The expected sup distance of the empirical flows is bounded by the average $U_i$. The free empirical flow in two dimensions has expected sup distance from its deterministic flow smaller than any fixed inverse logarithmic power for large $N$. Here is an elementary estimate. At a fixed time truncate to a square of radius $N^{1/16}$ and round to mesh $N^{-1/16}$, with expected error $O(N^{-1/16})$ by the second moment. On $O(N^{1/4})$ cells the expected total variation error is $O(N^{-3/8})$ by the multinomial variance and Cauchy–Schwarz. Multiply by the diameter to control transport. Sum the fixed-time bounds over a grid of $\lceil N^{1/32}\rceil$ intervals, and use the expected Brownian modulus $O(N^{-1/64}\sqrt{\log N})$ as in §16 in between. This proves the two-sided order in the isolated block.

Finally add the coordination coordinate from §3. For the exclusion convention replace its empirical terminal moment throughout the finite game by the moment of the opponents. The bounded smooth terminal data argument for the finite system is unchanged. Combining the block optima with the coordination equilibrium gives exact profiles, because each verification inequality continues to hold for deviations observing both systems. In any weak limiting equilibrium the passive moment of $k$ is zero and the projection argument of §3 removes all first-coordinate effort without reducing coordination reward. The displacements used to test non-monotonicity can keep both block coordinates fixed. Thus (27) gives the lower bound of Theorem 1 for the product with the indicated convexity and information properties. This proves Theorem 8.
