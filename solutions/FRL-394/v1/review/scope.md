# Mean instability and sampled divergence

The [archived question](../../../../questions/FRL-394/v1/) asks about the limiting mean-update matrix $B_\beta$ in the convention $h_\beta(z)=b_\beta-B_\beta z$ for $0<\beta<1$. The eight comparisons in `FrontierRL.Emphasis394.Certificate` give a four-state witness with a strictly negative real eigenvalue for every positive reward-rate gain $\eta$. The twelve comparisons in `FrontierRL.Sample394.Certificate` establish an additional result for a second four-state family. They concern actual sampled iterates with arbitrarily small importance-ratio mismatch and bounded traces. Both constructions use the unnormalized trace and the simultaneous reward-rate and feature-weight updates in equation (6) of He, Wan and Mahmood's [earlier workshop submission](https://openreview.net/references/pdf?id=xY8QI5Gtx#page=7) and [accepted version](https://openreview.net/pdf?id=V0vLQvqCkpY#page=7).

## What is sampled

In both constructions an action names one of four next states, and the transition implements that action. A state consists of a sign and a bit. The rewards are zero. Strictly positive policy probabilities in every row make both transition matrices positive, which implies irreducibility, aperiodicity and target-policy coverage. The feature has opposite nonzero values at states with the same bit, so its one-dimensional span excludes nonzero constants.

In the mean construction, the behavior policy chooses each destination with probability $1/4$. The target flips the sign with probability $u^2/16$ and independently sets the bit to one with probability $3/4$, where $u=(1-\beta)/4$. The feature is $x(s,b)=s(1+ub)$ for sign $s\in\{-1,1\}$ and bit $b\in\{0,1\}$. The finite expectation `path` in [the Lean file](../lean/Solution.lean) starts with the uniform stationary behavior law and $F_0=1$. Each recursive expectation sums over the actual behavior action and advances the trace by $F_{n+1}=1+\beta\rho_nF_n$.

In the sampled construction both policies use the same independent sign-flip probability $a=u^2/16$. Behavior refreshes the bit fairly and the target uses bit probability $r=1/2+e$, where $e=\min\{(1-\beta)/4,\varepsilon/4\}$ and $u=(1-\beta)e$. The feature is $x(s,b)=Ls(1+ub)$ with $L=2\sqrt{\eta}/u$. The construction `tape_exists` supplies a product law of sign flips and fair bits. Its finite-prefix identity `TapeLaw` specifies the conditional fresh-toss averages used in the proof. The state and trace at update $n$ use the first $n$ tosses. The current action and its importance ratio use the next toss, which also determines the next state. Training follows the behavior law. Target probabilities appear in the importance ratios and in the prediction-error calculation.

## What the eight mean comparisons cover

The [mean certificate](../lean/Solution.lean#L369-L431) contains the following checked statements.

- `checkedAssumptions` verifies positive normalized policy rows, the feature condition, zero rewards, the importance-ratio identity and invariance of the uniform behavior law.
- `checkedMarginals`, `checkedWeightedOccupancy` and `checkedTrace` give the finite state marginal, the exact finite weighted expectation and its limit. For every real test function $g$ on the four states, the finite expression is

  $$
  \mathbb E_\mu[F_n g(S_n)]
  =d_\mu g+\frac{\beta(1-\beta^n)}{1-\beta}\,d_\pi g.
  $$

  Here $d_\mu$ and $d_\pi$ are the explicit behavior and target stationary rows. The trace-weighted row in the limit has total mass $1/(1-\beta)$.
- `checkedField` gives convergence of the expected increment per unit step for every fixed pair $(j,\theta)$ to $-B_\beta(j,\theta)$, with $b_\beta=0$ and $B_\beta$ diagonal. `checkedMargin` bounds the feature entry $\lambda_\beta$ strictly below $-11u/64$.
- `checkedInstability` combines these facts with the real eigenvector $(0,1)$ and its strictly negative eigenvalue $\lambda_\beta$. The same instance works for every $\eta>0$ at each fixed decay. `checkedExpansion` also gives exact iterates $(0,(1-\alpha\lambda_\beta)^n)$ for the deterministic limiting mean map at any constant $\alpha>0$, starting from $(0,1)$.

The real eigenpair implies the spectral condition in the archived question. The identification of `path` with the finite-MDP expectation follows by conditioning once on the next action at each step. The mean field holds the estimate pair fixed throughout this calculation. Repeated application of the limiting mean map and the evolution of the random online update are different operations.

## What the twelve sampled comparisons cover

The [sampled certificate](../lean/Solution.lean#L2256-L2394) uses the second instance and proves the following statements.

- `checkedPolicies` verifies both policy rows, their ratio, and the pushforward of a fresh toss to the behavior action. `checkedInitialization` verifies invariance of the uniform behavior law. `checkedTransitionLaw` gives the behavior transition identity integrated against every test function of the observed finite prefix and the next state.
- `checkedUpdate` gives both coordinates of the actual recursion, including $F_0=1$. Both corrections use the same current pair $(j_n,\theta_n)$, the current trace $F_n$, the current action ratio $\rho_n$ and error $\delta_n=-j_n+(x_{n+1}-x_n)\theta_n$. The multipliers of $\alpha_n\rho_nF_n\delta_n$ are $\eta$ and $x_n$, respectively. `checkedSingularStart` explicitly verifies that zero initialization remains zero for every tape and step schedule.
- `checkedDeterminant` gives the determinant of the entire sampled update product as $\prod_{t<n}(1+\alpha_t W_t)$, where $W_t=\rho_t F_t[x_t(x_{t+1}-x_t)-\eta]$. `checkedMeanWidth` proves $c>0$ and the almost-sure limit $n^{-1}\sum_{t<n} W_t\to c$ for every probability law satisfying `TapeLaw` and every fixed initial physical state. The Lean proof adds a bounded telescoping potential to $W_t-c$, proves orthogonality of the resulting increments and applies a strong law. The [paper](../manuscript.md) also gives a trace-truncation argument for this average from every initial physical state. It uses the stationary expectation to identify the common truncated mean.
- `checkedTargetLaw` verifies the positive target stationary distribution, which has a fair sign and an independent Bernoulli $r$ bit. `checkedPrediction` evaluates the combined squared error under this law as

  $$
  R(j,\theta)=j^2+L^2[1+r(2u+u^2)]\theta^2.
  $$
- `checkedFixedSchedule` verifies that any constant positive step has the required monotone, divergent-clock properties. `checkedEveryLaw` gives eventual exponential norm growth for every probability tape law satisfying the specified finite-prefix identity, each initial state and each admissible deterministic schedule. `checkedDivergence` constructs one such probability law before choosing the schedule, verifies the policy-mismatch and feature conditions, bounds $1\le F_n\le 2/(1-\beta)$ on every tape, gives a positive step ceiling, and establishes norm and risk growth on a common almost-sure event for all four initial states.

## Scope of the growth guarantees

The sampled construction works for any prescribed $0<\beta<1$, $\eta>0$ and $\varepsilon>0$, with $|\rho_t-1|<\varepsilon$. Its feature scale depends on the gain and mismatch tolerance. The positive ceiling also depends on these parameters. In the Lean definitions `budget` and `ceiling`, with $X=L(1+u)$ and $M=2(1+2e)/(1-\beta)$, the explicit ceiling is

$$
K=M(\eta+X)(1+2X),\qquad
a_* =\min\{1,1/(2K),c/(2K^2)\}.
$$

This budget bounds one-step growth in the maximum-coordinate norm $\|z\|_\infty$. The written Euclidean argument can instead use $M\sqrt{\eta^2+X^2}\sqrt{1+4X^2}$ and its corresponding two-term ceiling. These are distinct numerical estimates. The sampled comparison uses the maximum-coordinate budget and the ceiling displayed above. The positivity comparison establishes $c>0$. The written calculation's sharper $c>\eta/(1-\beta)$ follows from the same algebraic bound on the coefficient of the mean width.

For each fixed deterministic schedule satisfying $0<\alpha_t\le a_*$, $\alpha_{t+1}\le\alpha_t$ and $A_n=\sum_{t<n}\alpha_t\to\infty$, the statement holds for Lebesgue-almost every fixed estimate pair and then almost every tape. The null sets can depend on the schedule. The conclusion holds simultaneously for all four initial physical states and every positive exponent strictly below the stated rate. In particular, behavior-stationary initialization follows by drawing the initial state uniformly and independently of the tape.

The proof bounds the log determinant in `log_growth`. The geometric argument in `area_ae` uses the area of the preimage of a norm ball at the first times the accumulated step size crosses successive integers. `interpolate` controls all intervening times, and `exchange` uses joint measurability and Fubini to establish the conclusion for almost every fixed initialization with probability one. This accommodates arbitrarily slowly diverging accumulated step sizes. The written proof uses the area of inverse images of squares, or disks in its Euclidean variant. It interpolates from the preceding clock crossing using a lower bound on how much of the norm each update preserves. Lean interpolates from the next crossing using an upper bound on one-step growth.

The conclusion in `Faster` is an eventual inequality $\|z_n\|_\infty\ge\exp(qA_n)$ for every $0<q<c/4$, or $0<q<c/2$ if $\alpha_t\to0$. The corresponding risk inequality holds at every exponent below twice this rate. Since $A_n\to\infty$, these inequalities give the log-liminf rates in the written theorem. The Euclidean norm has the same lower exponential rate by norm equivalence. The endpoint constants describe lower bounds on the growth exponent, with eventual inequalities at strictly smaller rates.

For zero rewards the true average reward and centered differential value are both zero. This identifies the checked quadratic risk with the sum of the squared reward-rate error and target-stationary mean squared value error for each realized estimate. The [source experiments](https://openreview.net/pdf?id=V0vLQvqCkpY#page=8) use a behavior-weighted value error modulo an additive constant. The numerical growth rate concerns the combined error on realized paths. An expected-error growth rate, a bound on each coordinate separately and a finite-time divergence threshold remain outside these comparisons.

The guarantees concern the two explicit fixed-decay families and the specified deterministic schedules. The normalized average trace of the source's endpoint method, exact on-policy sampling, uniform feature bounds in the sampled construction as $\varepsilon\to0$ at fixed gain, and schedules chosen from earlier rewards lie outside the stated comparison. The interpretation of the statements and the [prior-work assessment](literature.md) await human review.
