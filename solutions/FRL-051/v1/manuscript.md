# Learning rewards with a convex fit corrected for random transitions

**Yes.** In the known finite model of [FRL-051, revision 1](../../../questions/FRL-051/v1/), a pilot fit supplies a control variate for a second convex program. Averaging over two folds uses every demonstration in the corrected mean. The leading error bound depends on the noise in the expert's choices. Transition noise affects the sufficient sample threshold.

We address the well-specified question following [Schlaginhaufen and Kamgarpour, Theorem 4.5](https://arxiv.org/pdf/2605.14599v2#page=9). The method uses their decomposition of feature returns into action and dynamics terms. We give the argument below to specify exactly which expectations the learner needs.

## 1. Model and guarantee

At times $t=1,\ldots,T$ an agent in state $S_t$ chooses $A_t$. The initial law $\rho$ and the transition tables $P_t$ are known. The state and action sets are finite. The reward is $u^\top\phi_t(s,a)$, with known $d$-dimensional features and unknown true parameter $\theta$ in the closed Euclidean ball $\Theta$ of radius $R$ about zero. Assume $T,d\ge1$. The sum of features on **every** feasible suffix from any state has norm at most $B>0$. All vector norms without a subscript are Euclidean.

Write $J(u)$ for the optimal expected sum of rewards plus $\beta>0$ times total policy entropy. We allow known positive reference weights $w_t(a\mid s)$ by using the expected bonus $-\beta\log(\pi_t(A_t\mid S_t)/w_t(A_t\mid S_t))$. Weights one give ordinary entropy. Known excluded actions can be deleted as long as each state has an available action. All $n$ independent demonstrations follow the soft optimal policy for $\theta$. Only states and actions are needed. Set

$$
H=\nabla^2J(\theta),\qquad \lambda=\lambda_{\min}(H)>0,\qquad K=B^2/\beta.
$$

For $0<\delta<1$, define

$$
x=d\log 5+\log(8/\delta),\qquad
r=\min\left\{\frac{\beta}{4TB},\frac{\sqrt{\beta\lambda}}{\sqrt T K}\right\},
\qquad m=\lfloor n/2\rfloor .
$$

**Theorem.** Suppose $m\ge1$ and

$$
m\ge\frac{1024 B^2 x}{\lambda^2 r^2}.
$$

The algorithm in §2 returns $\widehat\theta\in\Theta$ with probability at least $1-\delta$ of

$$
\|\widehat\theta-\theta\|_H^2
:=(\widehat\theta-\theta)^\top H(\widehat\theta-\theta)
\le 676\frac{\beta x}{m}
\le 8192\frac{\beta d}{n}\log(e/\delta).
$$

The threshold is polynomial in the allowed quantities. Its dependence on $\lambda$ can be severe. Neither $\theta$ nor $H,\lambda$ is required by the algorithm. Section 6 gives a polynomial operation bound and sufficient numerical accuracy. The result includes a true parameter on the boundary of the ball.

## 2. Algorithm

For a trial parameter $u$ compute, backwards from $V_{T+1}^u=0$,

$$
Q_t^u=u^\top\phi_t+P_t V_{t+1}^u,\qquad
V_t^u(s)=\beta\log\sum_a w_t(a\mid s)\exp(Q_t^u(s,a)/\beta),\qquad
J(u)=\rho V_1^u.
$$

Here $P_tv(s,a)$ averages over the possible next states. The policy $\pi^u$ is proportional to the weighted exponentials. Put $F_t^u=\nabla V_t^u$ and $G_t^u=\nabla Q_t^u$. Differentiation gives

$$
G_t^u=\phi_t+P_t F_{t+1}^u,\qquad
F_t^u(s)=\sum_a\pi_t^u(a\mid s)G_t^u(s,a),\qquad
\nabla J(u)=\rho F_1^u .
$$

Thus $F$ and $G$ are conditional expected feature sums, with norms at most $B$. For a path $\tau$ write $Y=\sum_t\phi_t(S_t,A_t)$ and compute the following vector at a fitted pilot $p$.

$$
M^p(\tau)=F_1^p(S_1)-\rho F_1^p+
\sum_{t=1}^{T-1}\left(F_{t+1}^p(S_{t+1})-P_tF_{t+1}^p(S_t,A_t)\right).
$$

The first difference corrects randomness in the initial state. The others subtract the difference between what actually followed the chosen action and what the model predicted, in units of future features.

For any target vector $z$, let a fit return a feasible point within $\varepsilon=\beta/m^2$ in objective value of the minimum of

$$
f_z(u)=J(u)-u^\top z,\quad u\in\Theta .
$$

1. Divide the data into two fixed folds of sizes $m$ and $n-m$. Fit one pilot on each fold, taking $z$ to be its mean of $Y$.
2. On each fold, compute the mean of $Y-M^p$ using the pilot from the **other** fold. Pool the two means with weights equal to their fractions of the sample.
3. Fit once more with this pooled target. Return this last fit.

The two kinds of fit use exactly the same convex optimizer. The two pilots can be computed independently. The final target need not be realizable as a feature mean.

## 3. Action noise and environmental noise

For any parameter $u$ define the action differences and their sum

$$
A_t^u=G_t^u(S_t,A_t)-F_t^u(S_t),\qquad Z^u=\sum_t A_t^u.
$$

Here the superscript distinguishes a vector of differences from the action $A_t$. Substitution telescopes on every path to give

$$
Y-\nabla J(u)=Z^u+M^u .
$$

Under the policy $\pi^u$, the action differences have mean zero given the history through $S_t$. For **any** fixed $p$, the differences in $M^p$ have mean zero given the history just before the relevant state draw, under every policy in the same model. This gives orthogonality between distinct increments by conditioning on the past of the later one. In particular, under the expert law, $Z^\theta$ is orthogonal to $M^p$ for any fixed $p$.

The trajectory log-density has derivative $Z^u/\beta$ because only the action probabilities depend on $u$. Differentiate $\nabla J(u)=\mathbb E_u Y$ using this score and the decomposition above. It follows that

$$
\beta\nabla^2 J(u)=\mathbb E_u[Z^u(Z^u)^\top]\preceq\operatorname{Cov}_u(Y)\preceq B^2 I.
$$

The same argument starting at any state at any time gives $0\preceq\nabla^2 V_t^u(s)\preceq K I$. This proves convexity, $\lambda\le K$ and

$$
\sup_{t,s}\|F_t^p(s)-F_t^\theta(s)\|\le K\|p-\theta\|.
$$

For a pilot independent of a fresh expert path, condition on the pilot. Let $D=M^\theta-M^p$. The $T$ state-draw differences in $D$ are orthogonal, each the centered version of a vector of norm at most $K\|p-\theta\|$. Centering can only decrease its mean squared norm. Thus

$$
\mathbb E_\theta D=0,\qquad
\mathbb E_\theta\|D\|^2\le TK^2\|p-\theta\|^2.
$$

The corrected observation has mean $\nabla J(\theta)$ even with an inaccurate pilot. Its centered value is $Z^\theta+D$. Orthogonality gives the following inequality for any $v$ with $v^\top H v=1$.

$$
\operatorname{Var}_\theta\!\left(v^\top(Y-M^p)\right)
\le\beta+\frac{TK^2}{\lambda}\|p-\theta\|^2 .
$$

In particular the variance is at most $2\beta$ as soon as $\|p-\theta\|\le r$. We never need to estimate the expert's counterfactual action probabilities directly.

## 4. Local curvature controls constrained fits

Write $\|w\|_{H^{-1}}=\sqrt{w^\top H^{-1}w}$. For directions $a,b$, differentiate the second-moment identity from §3. The derivative of $Z^u$ is the derivative of $-\nabla J(u)-M^u$ along the fixed path. The first term is constant across paths. The second is a sum of centered state-draw differences since the transition laws are fixed. Both are orthogonal to $Z^u$ under policy $\pi^u$. Only the score term remains, giving the identity of [Lemma A.10](https://arxiv.org/pdf/2605.14599v2#page=19),

$$
D^3 J(u)[a,b,b]=\beta^{-2}\mathbb E_u[(a^\top Z^u)(b^\top Z^u)^2].
$$

Each action difference has norm at most $2B$, hence

$$
|D^3 J(u)[a,b,b]|\le(2TB/\beta)\|a\|\, b^\top \nabla^2 J(u)b.
$$

Along the segment from $\theta$ to $\theta+h$, multiply the directional second derivative by $\exp(2TB\|h\|s/\beta)$ at fraction $s$ of the segment. Its derivative is nonnegative. For $\|h\|\le r$, the Hessian everywhere along the segment is at least $e^{-1/2}H\succeq H/2$. Taylor's formula with integral remainder now gives

$$
f_z(\theta+h)-f_z(\theta)
\ge \tfrac14\|h\|_H^2-a_z\|h\|_H,
\qquad a_z=\|z-\nabla J(\theta)\|_{H^{-1}}.
$$

**Localization.** Suppose $4a_z+2\sqrt\varepsilon<r\sqrt\lambda$. Every fit $u$ from §2 then satisfies

$$
\|u-\theta\|_H\le4a_z+2\sqrt\varepsilon .
$$

Indeed, convexity makes every point on the feasible segment from $\theta$ to $u$ cost at most $f_z(\theta)+\varepsilon$. Within the local ball, writing $y=\|h\|_H$, this implies $y^2/4\le a_z y+\varepsilon$ and hence $y\le4a_z+2\sqrt\varepsilon$. A first point at Euclidean distance $r$ would have $y\ge r\sqrt\lambda$, a contradiction. This argument uses neither stationarity of the constrained fit nor an interior parameter.

## 5. Finite-sample calculation

Use a fixed $1/2$-net of the unit sphere with at most $5^d$ points. A maximal separated set suffices by packing disjoint balls of radius $1/4$ in the ball of radius $5/4$. Twice the largest absolute projection on the net bounds the Euclidean norm. The nets are only for analysis.

**Pilot fits.** Each projection of $Y$ on the net belongs to $[-B,B]$. Hoeffding's inequality and a union bound give, on each fold, with failure probability at most $2\cdot5^d e^{-x}=\delta/4$,

$$
\|z-\nabla J(\theta)\|\le2B\sqrt{2x/m}\le3B\sqrt{x/m}.
$$

For this target, using $\beta\lambda\le B^2$ and $x\ge1$,

$$
4a_z+2\sqrt\varepsilon
\le 14 B\sqrt{\frac{x}{m\lambda}}
\le \tfrac{14}{32}r\sqrt\lambda .
$$

By §4 both good pilots lie within Euclidean distance $r$ of $\theta$.

**Corrected means.** Fix one fold. Condition only on its opposite pilot and consider pilot values within the radius. Within this fold the observations remain independent. For a unit net point $u$ let $v=H^{-1/2}u$. Section 3 gives variance at most $2\beta$ in direction $v$. The absolute centered projection is bounded by

$$
C=2(T+1)B/\sqrt\lambda
$$

because $\|Y-\nabla J(\theta)\|\le2B$ and $\|M^p\|\le2TB$. The assumed threshold implies $m\ge C^2 x/\beta$. Indeed $r\le\beta/(4TB)$ and $B^2\ge\beta\lambda$. Scalar Bernstein thus bounds the absolute error of a projected mean by

$$
2\sqrt{\beta x/m}+\tfrac23 C x/m\le3\sqrt{\beta x/m}
$$

except with conditional probability $2e^{-x}$. Take a union bound over the net and integrate over the opposite pilot. For each fold the probability of having a good opposite pilot and a corrected mean error exceeding $6\sqrt{\beta x/m}$ in the inverse Hessian norm is at most $\delta/4$. We did not condition jointly on both pilots or assert independence of the two corrected means.

Combining the four events costs at most $\delta$. Their intersection gives the same error bound on the pooled target by the triangle inequality. Hence

$$
4a_z+2\sqrt\varepsilon\le26\sqrt{\beta x/m}
\le26B\sqrt{\frac{x}{m\lambda}}
\le\tfrac{26}{32}r\sqrt\lambda .
$$

Apply localization and square. Finally $m\ge n/3$ for $n\ge2$ and $x\le4d\log(e/\delta)$. This proves the theorem.

## 6. Computation and precision

For $R=0$ return zero. Otherwise use real arithmetic with unit-cost addition, multiplication, division, comparisons, square root, exponential and logarithm. Evaluate the two recursions in §2 on the input tables, shifting all logits by their maximum before exponentiating. One sweep takes order $T|\mathcal S|^2|\mathcal A|d$ operations for dense tables. The corrections can be read from tables in order $nTd$ operations after the pilot sweeps. Neither a matrix inverse nor an enumeration of trajectories or directions is used by the learner.

For each fit run projected gradient descent starting at zero with step $1/K$ and

$$
l=\max\{1,\lceil4KR^2/\varepsilon\rceil\}
$$

iterations. Each step uses the gradient $\nabla J(u)-z$ and projects onto the Euclidean ball by radial clipping. Return the mean of the $l$ updated points. To see the tolerance, let the supplied gradient at each step differ from the exact gradient by norm at most $e_g=\varepsilon/(4R)$. For any feasible comparison $v$ and current and updated points $u,u^+$, smoothness, convexity and the projection inequality give

$$
f_z(u^+)-f_z(v)
\le \tfrac K2\left(\|u-v\|^2-\|u^+-v\|^2\right)+2R e_g.
$$

Indeed, upper-bound $f_z(u^+)$ by its quadratic model at $u$, lower-bound $f_z(v)$ by its tangent and use the nonpositive inner product of the projection residual with $v-u^+$. Summing and using convexity at the average bounds the error by $2KR^2/l+2R e_g\le\varepsilon$. This holds for each exact target, including the one defined by the actual approximate pilots.

For an explicit robustness bound keep projection, table averaging and sample sums exact. Suppose each backward update of $V$ and $F$ has local error at most $\zeta$ per state, in absolute value and Euclidean norm respectively, relative to the recursion applied to the supplied next tables. The soft maximum is 1-Lipschitz in sup norm, so the value errors are at most $T\zeta$. The soft policy has Lipschitz constant $2/\beta$ from sup norm of scores to total $\ell_1$ distance, by summing the absolute directional derivatives of its probabilities. Comparing the two feature recursions, propagate the previous feature error with the approximate policy, and charge the change in policy against the true $G$ bounded by $B$. This gives row errors at most

$$
\Gamma\zeta,\qquad \Gamma=T(1+2TB/\beta).
$$

In this comparison the approximate policy is the exact soft policy for the supplied next values. Any additional row computation error is included in the local tolerance. Correcting with approximate pilot tables therefore changes the target by at most $2T\Gamma\zeta$. Taking $\zeta\le e_g/((1+2T)\Gamma)$ suffices for every gradient, including both target and current table errors. This is an operation bound with explicit oracle tolerances. We do not claim a bit complexity theorem for arbitrary real input data.

## 7. Eight demonstrations with an irrelevant payoff

In a two-step example the agent first chooses $a\in\{-1,1\}$ at a fixed start. The world draws a fair sign $y$ independently. The second step has just one action. The scalar features at the two steps are $a$ and $Cy$, with $C\ge0$. Take $\beta=1$, $\Theta=[-1,1]$ and ordinary entropy. The two actions induce the same lottery, so $J(u)=\log(e^u+e^{-u})$ and $\mu=J'(\theta)=\tanh\theta$ is the expert's mean action.

For every pilot, $M^p=Cy$. The ordinary feature sum $a+Cy$ has variance $1-\mu^2+C^2$. The corrected observation $a$ has variance $1-\mu^2=H$. The expected objective and the expert's behavior are unchanged as $C$ increases.

Take $\theta=\tfrac12\log3$, so the probability of the positive action is $3/4$. Ask how often an **exact** constrained fit favors that action. Split a tie with a fair coin. Since $J$ is even and strictly convex, the fitted sign agrees with the target's sign, including when the optimum is an endpoint. With $n$ demonstrations let $i$ count positive actions and $j$ positive state draws. Their joint probability is $\binom ni\binom nj 3^i/8^n$. A positive uncorrected fit requires $2(i+Cj)>n(1+C)$. The corrected criterion sets $C=0$.

With $C=3$ and $n=8$ the respective probabilities of choosing the correct sign are

$$
\frac{350477}{524288}\ \text{(ordinary)},\qquad
\frac{3807}{4096}\ \text{(corrected)}.
$$

This is an exact small-sample comparison of two estimators. It uses the sign of the fit as an interpretable outcome. It does not use the large-sample threshold in §1 or measure the squared parameter loss.

## 8. Interpretation

The correction uses a fitted model of future features **under the pilot policy** and the true transition probabilities **under the observed action**. Replacing the latter by rollouts under the pilot could spoil the exact conditional mean. Known tables let the learner retain centering even when the initial estimate is poor. The theorem concerns correctly specified soft experts and a known stochastic world. Learning the transition kernel from the same demonstrations, recovering preferences that vary across episodes, or fitting a misspecified reward class would require further arguments.

The [formal scope](review/scope.md) separates the checked finite identities and deterministic bounds from the statistical argument. See also the [literature comparison](review/literature.md).
