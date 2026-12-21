# Efficient control from one score per episode

**Yes.** After a fixed polynomial startup, a learner can match the leading high-probability regret rate of [Zhang, Chen, Lee, Du and Wang](https://proceedings.mlr.press/v267/zhang25l.html) using polynomial time. Their method may keep exponentially many policies. Here the optimization variables are state and action frequencies together with flows to successor states. A single randomized policy collects the data for each estimation phase.

The useful prediction target is the difference between an action's expected return and its state's average. A regression on episode totals can leave individual rewards badly wrong. Its error in predicting the sum along a path controls the variance that matters for estimating those differences. Sample splitting makes the comparison possible.

The [Lean certificate](lean/Solution.lean) proves the statistical guarantee for the chronological learner and checks the finite observation and action rules, the optimization schedule and facts about the size of rational solutions. The polynomial bit-time argument below uses the standard exact rational linear programming theorem. It is a written implementation proof. [Scope and limitations](review/scope.md) records this division. Human technical review is pending.

We address [revision 1 of FRL-084](../../../questions/FRL-084/v1/). The [prior-work comparison](review/literature.md) traces the confidence-set flows, the log design criterion and the use of whole returns to estimate action advantages.

## Setting and result

Let $S,A,H,K$ be positive integers. The learner knows the labels, horizon and episode budget. The initial distribution $\mu$, transition kernel $P$ and reward laws are fixed and unknown. The last two may vary by stage. A policy for an episode is a randomized Markov policy chosen from the preceding observations. Sample a fresh action at each visit. The environment uses fresh draws from its laws conditional on all earlier history. Given the visited states and actions, rewards are independent draws from their stage, state and action laws on $[0,1]$. The only reward feedback is their sum $Y$. There is no simulator access.

Write $V^\rho$ for the expected return of policy $\rho$ from $\mu$. Regret is the random sum of expected gaps

$$
 R_K=\sum_{k=1}^K \Delta(\rho_k),\qquad \Delta(\rho)=V^*-V^\rho.
$$

Here $V^*$ is the best initial value, attained by a deterministic Markov policy. The policies in this expression include action rounding. The probability statement concerns the random sequence of deployed policies. Individual realized rewards can still fluctuate.

**Theorem.** Take $0<\delta<1$, $D=HSA$, $x=\log_2(2/\delta)$ and

$$
 L_*=22+16\log_2(DK+2)+x,\qquad
 q(D,x)=10^4\big[416\cdot2^{30}D(53+16D+x)\big]^{416}.
$$

A learner using one bounded-precision approximation of each episode total has, with probability at least $1-\delta$,

$$
 R_K\le 2\left[2^{28}H\sqrt{DKL_*}
       +10(2^{30}DL_*)^{104}+\frac1{32}\right].
$$

For $K\ge q(D,x)$, with the same confidence it satisfies

$$
 R_K\le 2(2^{28}+33/32)\,H\sqrt{DKL_*}.
$$

The constants and polynomial are uniform. The leading scale $H\sqrt{DK}$ is $\sqrt{SAH^3K}$. The computation takes polynomial time in $S,A,H,K$ and the number of confidence bits, including planning. The large powers make the bound useful for an asymptotic question. It gives little guidance on the episode budget of a practical run.

**Observation conventions.** Append the same known state label after the last action. Terminal continuation value is zero. This represents a process that reveals only the $H$ visited state and action pairs, even though the formal paths store one final successor. That label is chosen before training. The procedure below first assumes an exact binary prefix of each total. A randomized rounding argument then replaces this with one approximation and proves the displayed theorem. In either case the data for planning contain only the observed path and a single integer bin per episode.

## Algorithm at a glance

For the prefix procedure use confidence parameter $\alpha\in(0,1)$. Set

$$
 b=\lceil\log_2(1/\alpha)\rceil,\quad
 L=20+b+\lceil\log_2((DK+2)^{16})\rceil,\quad
 B=2^{30}DL,\quad n=4\lceil\log_2(K+1)\rceil.
$$

Store the integer $\lfloor 2^nY\rfloor$ and use that integer divided by $2^n$ in the estimator. Use $\alpha=\delta/2$ for the final construction.

Fix a state label for empty empirical rows, one fallback action, and a total order on flow coordinates for resolving ties. At zero state mass choose the fallback action. All these choices are independent of the instance. Start with a score vector $g=0$, allowance $E_0=H$ and block length $T=B^{100}$.

1. If fewer than $3T$ episodes remain, play the previous design policy to the end. If no epoch has run, use the fallback.
2. **Calibration.** Reset empirical counts. For $T$ episodes, solve the optimistic flow program below using earlier calibration paths. From the completed block compute one policy $\pi$ for collecting data.
3. **Fit.** Play $\pi$ for $T$ fresh episodes and fit a vector of row rewards from the totals.
4. **Credit assignment.** Play $\pi$ for another $T$ episodes. Use residual averages and a backward value recursion to compute the next $g$. Replace $E_0$ by the new allowance, double $T$, and repeat.

The statistical analysis first uses exact rational action probabilities. The finite-bit version couples to this procedure at the end.

## Policies and visits

A row $i=(h,s,a)$ includes its stage. Let $X_i$ indicate a visit to it, $r_i$ be its mean reward and $d_i^\rho=\mathbb E_\rho X_i$ its expected occupancy. Conditional on $X$, the total has mean $X^\top r$ and variance at most $H/4$. Write $d_R^\rho$ for occupancies under comparison dynamics $R$, including a specified initial law. For any fixed dynamics these occupancies sum to $H$ and form a convex polytope as the policy varies. The flow equations below show how to realize each feasible point by a Markov policy.

Use $V_h^*(s)$ for the optimal continuation value and $P_i f$ for expectation over the next state. Define

$$
 a_i^*=V_h^*(s)-r_i-P_i V_{h+1}^*,\qquad
 \Delta(\rho)=d^\rho a^* .
$$

Products with occupancies denote dot products. The first expression lies in $[0,H]$. The equality follows by telescoping with terminal value zero. Fix an optimal policy $\rho_*$ for analysis.

## Epoch invariant

The score update carries forward a nonnegative score vector $0\le g\le 8H^2$ and an error allowance $E_0>0$ with the following simultaneous property for all randomized Markov policies

$$
 \tfrac34\Delta(\rho)-E_0\ \le\ d^\rho g\ \le\
 \tfrac54\Delta(\rho)+E_0. \tag{1}
$$

Start with $g=0,E_0=H$. In a full epoch use three fresh blocks each of length $T$, beginning at $T=B^{100}$ and doubling after every epoch. Set $E$ to a power of two rounded up from $2^{18} H\sqrt{DL/T}$. In the first epoch $E\le E_0$, and later $E\le E_0\le2E$. Write $M(\rho)=1+\Delta(\rho)/E_0$. It is used only to analyze coverage.

We will obtain epoch regret at most $C T E_0+B^{12}$ and reconstruct (1) with $E$ in place of $E_0$. If the remaining budget is less than $3T$, stop the epoch procedure. Use the preceding epoch's **design** policy for the balance, or an arbitrary policy if no epoch finished. This costs $O(T E_0)$ in the former case since the preceding input allowance is at most $2E_0$ except right after epoch one, when $O(TH)$ is absorbed into the additive term. The first epoch also costs only $3B^{100}H$. Summing a geometric series in $\sqrt{T}$ and at most $L$ additive errors gives the claim.

## A uniform comparison for nonnegative costs

Treat $\mu$ as row 0. Given $n_i$ observed draws of a categorical row let $w_i=1/(1+n_i)$, take the point mass at the fixed anchor at zero count and otherwise its empirical distribution $\widehat P_i$. Let $u=1/(10^4 H)$. Intersect the simplex with

$$
 |R_{ij}-\widehat P_{ij}|\le u\widehat P_{ij}+64 L w_i/u
 \quad\text{for every coordinate }j. \tag{2}
$$

The actual row belongs to this set on a common high probability event. In detail Bernstein bounds empirical error by $\sqrt{2P_{ij}L/n_i}+2L/n_i$ for positive counts. The square root is at most $uP_{ij}/4+2L/(u n_i)$. Move the $uP_{ij}/4$ term to the left when replacing $P_{ij}$ by $\widehat P_{ij}$. This yields (2), and every member of (2) satisfies

$$
 |R_{ij}-P_{ij}|\le 4uP_{ij}+256 L w_i/u.
$$

Supply each block with independent streams of row draws, revealed only on visits. A union over streams, coordinates and prefix lengths gives the event even under adaptive data collection.

For every policy and every $0\le f\le F$ entrywise, on this event

$$
 |d_R^\rho f-d^\rho f|
 \le .01\, d^\rho f + B^4 F(w_0+d^\rho w). \tag{3}
$$

Indeed the comparison cost-to-go is between zero and $HF$. At each row its one-step expectation under $R$ is bounded above and below by $1\pm4u$ times its expectation under $P$, plus or minus $256 S L w_i HF/u$. Iterate backwards through the fixed action probabilities and initial row using the **true** $P$ in the bounds. Each immediate cost receives a factor between $(1-4u)^{H+1}$ and $(1+4u)^{H+1}$, both within .01 of one. Each additive error is transported under true occupancy and multiplied by at most two. This proves (3) without a net over policies or costs. If both initial laws are the same, omit $w_0$.

## Block one · calibration at controlled regret

Start counts afresh. For episode $k=1,\ldots,T$, take $w_i$ at the beginning of the episode, $w_0=1/k$. Choose a policy and model maximizing $d_R^\rho w$ subject to (2) including row 0 and $d_R^\rho g\le 3E_0$. Use a linear program on flows with each successor flow bounded by the occupancy times the two coordinate bounds in (2), its sum equal to that occupancy, initial state flows in the initial set and usual state balance. More explicitly use nonnegative variables $z_s$ for the initial state mass, $x_{hsa}$ for occupancies and $q_{hsaj}$ for successor flows at $h<H$. If $\ell,r^+$ are the bounds of (2) intersected coordinatewise with $[0,1]$, impose

$$
 \begin{aligned}
 \ell_{0s}\le z_s\le r^+_{0s},\quad &\sum_s z_s=1,\quad \sum_a x_{1sa}=z_s,\\
 \ell_{ij}x_i\le q_{ij}\le r^+_{ij}x_i,\quad
 &\sum_j q_{ij}=x_i,\quad
 \sum_a x_{h+1,j,a}=\sum_{s,a}q_{h,s,a,j}.
 \end{aligned}
$$

Maximize $xw$ subject also to $xg\le3E_0$. For $x_i>0$, $q_i/x_i$ gives an allowed transition row. At zero mass choose any allowed row, for example the center. The corresponding policy uses $x_{hsa}/\sum_b x_{hsb}$ whenever the denominator is positive. This proves the LP represents exactly the claimed occupancies. Normalize into a policy $\rho_k$, and execute it in the real system. On infeasibility use the fixed fallback for that episode, the rest of calibration and both estimation blocks of this epoch. Compute the score update from the observed batches as usual. The next epoch starts afresh. On the good event all the required programs are feasible.

Each true policy with $\Delta\le E_0$ is feasible in the true model by (1). Consequently, with $d_k=d^{\rho_k}$, the LP and (3) give

$$
 \sup_{\Delta(\rho)\le E_0}d^\rho w\le 1.01d_k w+B^4(1/k+d_k w),\qquad
 \Delta(\rho_k)\le 8E_0+B^8(1/k+d_k w). \tag{4}
$$

The second assertion uses (3) in the reverse direction on $g$, then (1). Even actions chosen on zero comparison flows are covered by the uniform comparison.

Let $X_k$ be the trajectory incidence and $Z_k=X_k^\top w/H\in[0,1]$. Its conditional mean is $d_k w/H$. Convexity gives $e^{-z}\le1-(1-e^{-1})z$ on this interval. The exponential of the cumulative sum of $(1-e^{-1})d_k w/H-Z_k$ is a nonnegative supermartingale starting at one. Hence outside probability $e^{-L}$,

$$
 \sum_k d_k w\le 2\sum_k X_k^\top w+2HL
 \le 2D(1+\log(T+1))+2HL.
$$

The last bound adds harmonic series for actual visits. Thus calibration regret is at most $8TE_0+B^{12}$, and by monotonicity the final weights $w^c$ satisfy $\sup_{\Delta\le E_0}d^\rho w^c\le B^8/T$. For arbitrary $\rho$, mix its true occupation with that of $\rho_*$ using weight $1/M(\rho)$ on $\rho$. The mixture is attainable and has gap at most $E_0$. Nonnegativity therefore gives $d^\rho w^c\le B^8 M(\rho)/T$.

Take the calibration empirical model $(\bar P,\bar\mu)$. By (3) its occupancies satisfy, simultaneously,

$$
 |\bar d^\rho f-d^\rho f|\le .01\,d^\rho f+B^{13} F M(\rho)/T. \tag{5}
$$

## Choosing one exploratory policy

Let $\lambda=B^{15}/T$. Use the calibration model's flow polytope with the additional inequality $\bar d g\le 4E_0$. All policies with true gap at most $E_0$ are feasible by (1) and (5). Every feasible policy has true gap at most $9E_0$. Indeed $8H^2 B^{13} M/T\le .001(E_0+\Delta)$ from $T\ge B^{100}$, and feasibility forces

$$
 .99(.75\Delta-E_0)-.001(E_0+\Delta)\le4E_0 .
$$

Find $\bar m$ in this polytope with

$$
 \sup_{\bar d\text{ feasible}}\sum_i \frac{\bar d_i}{\bar m_i+\lambda}\le 2D. \tag{6}
$$

Obtain the initial $x$ by solving the empirical flow program with zero objective and the displayed score cap. Break ties by a fixed lexicographic ordering of the visible coordinates, here and in all linear programs. If the initialization fails, use the fallback for both estimation blocks and update the score as usual. On the good event, the unknown optimal policy witnesses feasibility. Its identity is never an input to the algorithm. At zero state mass choose the fixed fallback action.

Use the gradient of $\Phi(x)=\sum_i\log(x_i+\lambda)$ at a feasible $x$ in a linear maximization oracle, obtaining a vertex $y$. Stop when $(y-x)\cdot\nabla\Phi(x)\le D$, which implies (6) since $x\cdot\nabla\Phi(x)\le D$. Otherwise move toward $y$ by fraction $\lambda^2/2$. The gradient is $1/\lambda^2$-Lipschitz and squared diameter is at most $D$, so each move increases $\Phi$ by at least $D\lambda^2/4$. Its range is at most $D\log((1+\lambda)/\lambda)$. Since $1/\lambda\le T$ and $\log(1+1/\lambda)\le1/\lambda$, the first successful test lies among the first $4T^3+1$. Impose this cap and take the first success. Return the fallback policy on exhaustion. The oracle itself needs no logarithms.

Normalize $\bar m$ to a single randomized Markov policy $\pi$, with true occupancy $m$. For $\rho$ of gap at most $E_0$, apply (5) to the coordinate indicators at $\rho$ and $\pi$, using $M\le10$. Then $d_i^\rho\le 2(\bar d_i^\rho+\lambda)$ and $\bar m_i+\lambda\le 2(m_i+\lambda)$. By (6) the coverage sum in the true model is at most $12D$. Apply the same true occupancy mixing argument as above to obtain

$$
 \boxed{\displaystyle \sum_i \frac{d^\rho_i}{m_i+\lambda}\le 12D M(\rho) \quad\text{for all }\rho.} \tag{7}
$$

Execute $\pi$ throughout the next two independent blocks. Their regret combined is at most $18TE_0$.

## Block two · control the path residual

On $T$ independent trajectories under $\pi$ fit a vector $\bar r\in[0,1]^D$ by minimizing mean squared error for predicting $Y$ by $X^\top \bar r$, to within $1/T$ empirical loss. Use the recorded rounded totals in this fit. Start at zero. At step $j$, starting at $j=0$, set the direction endpoint to one on each strictly negative empirical gradient coordinate and zero elsewhere. Move a fraction $2/(j+2)$ toward that endpoint. The Hessian has operator norm at most $2H$ since each feature vector has squared norm $H$. By convexity and the box diameter, a step of size $\gamma$ reduces suboptimality $c$ to at most $(1-\gamma)c+HD\gamma^2$. The first step gives at most $HD$, and induction bounds the loss gap after $j\ge1$ steps by $4HD/(j+2)$. Use $8HDT$ steps.

Let $e=r-\bar r$. With high probability the squared **conditional mean** residual under this policy satisfies

$$
 \beta=\mathbb E_\pi[(X^\top e)^2]\le B^4/T. \tag{8}
$$

For fixed candidate $z$ put $u_X=X^\top(r-z)$, $\nu=Y-X^\top r$. Its excess loss over the true parameter is $Z=u_X^2+2u_X\nu$, of mean $\beta_z=\mathbb E u_X^2$, magnitude at most $H^2$ and second moment at most $9H^2 \beta_z$. Bernstein's inequality yields $\beta_z\le2\widehat{\mathbb E}Z+100 H^2 t/T$ except on probability $e^{-t}$. Take $t=4DL$ and a cube grid of coordinate mesh $1/(T^2 H^2)$, whose log cardinality is at most $2DL$. Both empirical and population squared loss change by at most $2/T^2$ upon rounding to the grid. Apply the resulting simultaneous inequality to $\bar r$. The same bound holds if each $Y$ was first rounded to within $(K+1)^{-4}$ in $[0,H]$, as the additional per-loss change is at most $2H/(K+1)^4$. More precisely, the change in the excess loss is at most $2H/(K+1)^4$ by cancellation of the squared response. The resulting bound on $\beta$ is

$$
 2/T+4H/(K+1)^4+6/T^2+400H^2DL/T\le B^4/T.
$$

The grid only appears in the proof.

## Block three · recover the residual advantage

Condition on both previous blocks. Define $U_h(s)=V_{e,h}^{\pi}(s)$, the expected remaining sum of residual rewards from that state, with terminal value zero. In the final block use $Z=Y-X^\top\bar r$. For $i=(h,s,a)$ estimate

$$
 A_i=e_i+P_i U_{h+1}-U_h(s)
$$

by subtracting the sample mean of $Z$ over visits to $(h,s)$ from the mean over visits to $i$. Use zero if either group is empty and clip the difference to $[-2H,2H]$. Call this estimate $\widehat A_i$. For $m_i>0$ the difference of population means is exactly $A_i$. Given the state, the past is independent of the current fresh action, and future conditional means obey the Markov recursion. This is the reason to implement the design with fresh independent actions. This calculation uses the exact total for analysis. The estimator substitutes the recorded total, with the rounding error included below.

For either group its conditional variance of $Z$ is at most $H/4+\beta/m_i$ by conditioning on $X$. Furthermore

$$
 m_i\operatorname{Var}_{P_i}(U_{h+1})\le \beta . \tag{9}
$$

To see this, condition $X^\top e$ on the prefix through the current action, then add the next state. The new conditional expectation is a fixed prefix sum plus $U_{h+1}(s_{h+1})$. The expected conditional variance contributed by that increment cannot exceed the second moment of $X^\top e$, and all prefixes ending in row $i$ contribute the indicated variance times their combined probability.

Use the same final block to estimate the transitions $\tilde P$ by empirical frequencies, with missing rows set to the point mass at the anchor, and let $\tilde r=\bar r+\widehat A$. Put $W=V^*-U$, $v_i=\operatorname{Var}_{P_i}(V^*_{h+1})$. Both $W$ and $v$ are fixed given earlier blocks. Algebra gives

$$
 \tilde r_i+\tilde P_i W_{h+1}-W_h(s)=-a_i^*+\xi_i,\qquad
 \xi_i=\widehat A_i-A_i+(\tilde P_i-P_i)W_{h+1}. \tag{10}
$$

We have $|W|\le 2H$, $|A_i|\le2H$, $|\xi_i|\le8H$. By (9), $\operatorname{Var}_{P_i}(W_{h+1})\le2v_i+2\beta/m_i$ on the support.

For every row with $m_i\ge\lambda$, the visit count is at least $Tm_i/2$ outside probability at most $e^{-T m_i/8}$ per row. Here $Tm_i/8\ge L$. The count of visits to the state is at least the count for this action. Hence $Tm_i/2$ is a common lower bound for the sample sizes of all three scalar estimates on the good count event. For each group separately, conditional on membership indicators its selected observations are independent with the corresponding conditional law. Apply two-sided Bernstein to both group means and to successor samples of $W$ on row $i$, each with tail parameter $L$. For each mean integrate its own conditional tail on the count-good event of that group before taking the union. Conditioning on both membership patterns together could bias one of the means. A union bound handles their overlap. Rounding totals adds at most $2/(K+1)^4$ to a difference. Thus simultaneously

$$
 |\xi_i|\le 128\sqrt{\frac{(H+v_i)L}{T(m_i+\lambda)}}+
 \frac{B^{18}}{T(m_i+\lambda)}. \tag{11}
$$

Indeed replacing $m_i$ by $m_i+\lambda$ loses at most two on these rows. The terms from $\beta/m_i$ are at most $32\sqrt{\beta L/T}/m_i$, covered by the second term using (8), as are the range terms $O(HL/(Tm_i))$. For $m_i<\lambda$ the second term alone exceeds $8H$.

The induction also needs **coordinatewise** successor estimates for every row, including rare ones. Write $\tilde n_i$ for the count in the final block and $\tilde w_i=1/(1+\tilde n_i)$. For each successor $j$, condition only on the row-visit pattern. At positive count the selected successor indicators are independent Bernoulli draws of mean $P_{ij}$. The same Bernstein calculation used for (2) gives

$$
 |\tilde P_{ij}-P_{ij}|\le4uP_{ij}+256L\tilde w_i/u.
$$

At zero count the right side exceeds one. Integrating over the patterns and taking a union over the $DS$ coordinates costs at most $2DS e^{-L}$. The two conditional means and the scalar successor estimate cost at most $6D e^{-L}$ in total on adequate group counts. The count bound costs at most $D e^{-L}$. Thus $(8+2S)D e^{-L}$ covers all final-block failures, with slack. These estimates require no independence between tests on the same batch.

For any policy, $\sum_i d_i^\rho v_i\le2H^2$. Telescope the squares of $V_h^*$ and use

$$
 (V_h^*)^2-(P_i V_{h+1}^*)^2\le 2H(r_i+a_i^*),\qquad d^\rho(r+a^*)=\mu V_1^*\le H.
$$

Cauchy–Schwarz in (11), using this variance bound, $\sum d_i^\rho H=H^2$, and (7), now gives

$$
 d^\rho|\xi|\le 768H\sqrt{D L M(\rho)/T}+ B^{20}M(\rho)/T
 \le .005(E+\Delta(\rho)). \tag{12}
$$

Here $\sqrt M\le M$, $E M\le E+\Delta$, and $B^{20}/T\le .001 E$. The coefficient of $H\sqrt{DL/T}$ is absolute. This is where a worst-case range bound for the reward sum would have lost a factor of $\sqrt H$.

## Closing the induction

For the proof only, evaluate the final model with the **true** initial distribution, writing $\tilde d^\rho=d_{\tilde P,\mu}^\rho$. The dynamic program itself needs no initial law. The final row weights satisfy $\tilde w_i\le4\lambda/(m_i+\lambda)$, by the count bound when $m_i\ge\lambda$ and the trivial bound otherwise. Thus (3) without row 0 and (7) yield uniformly

$$
 |\tilde d^\rho f-d^\rho f|\le .01\,d^\rho f+B^{22} F M(\rho)/T
 \le .01\,d^\rho f+.001(E+\Delta(\rho)) \tag{13}
$$

for $0\le f\le F\le8H^2$. This includes functions fitted on the very same block.

Compute optimal finite-horizon values $\tilde V^*$ using $\tilde r,\tilde P$, and return

$$
 g'_i=\tilde V_h^*(s)-\tilde r_i-\tilde P_i\tilde V_{h+1}^* .
$$

The rewards lie in $[-2H,1+2H]$, so these greedy gaps are nonnegative and at most $H(1+4H)\le8H^2$. Define $J(\rho)=\tilde d^\rho(a^*-\xi)$. By (13) applied to $a^*$ and $|\xi|$, then (12),

$$
 |J(\rho)-\Delta(\rho)|\le .03\Delta(\rho)+.02 E .
$$

Consequently $-.02 E\le\min_\rho J(\rho)\le .02 E$ by evaluating at $\rho_*$ for the upper bound. Telescoping (10) gives $J(\rho)=\mu W_1-\tilde d^\rho\tilde r$, so

$$
 \tilde d^\rho g'=J(\rho)-\min_\sigma J(\sigma).
$$

It differs from $\Delta(\rho)$ by at most $.03\Delta(\rho)+.04 E$. More precisely, applying (13) again yields

$$
 \frac{.969\Delta-.041E}{1.01}\le d^\rho g'\le
 \frac{1.031\Delta+.041E}{.99}.
$$

The argument uses the nonnegative $g'$ and divides by $1\pm.01$. This proves (1) at the next epoch with allowance $E$. Comparison of nonnegative costs lets a coarse model suffice. Only the fixed reference $W$, independent of the last block, needs a variance-sensitive transition estimate.

## From one block to the whole history

**High probability.** Per epoch the row streams and calibration martingale cost at most $[2(D+1)SK+1]e^{-L}$, since no stream has more than $K$ revealed draws. The regression net costs at most $e^{-L}$ after accounting for its cardinality. Add the final-block probability above and sum over at most $K$ epochs. Since $S\le D$, the result is at most $100(DK+2)^5 e^{-L}\le\alpha/2$ by the definition of $L$. Each argument is conditional on prior observations satisfying the earlier premises. A first-failure decomposition charges the next failure without conditioning the data on future success.

A calibration batch is sequential. Each next action law uses the current prefix of observed states and actions. The two later batches have a policy fixed by the calibration data. The score for the following epoch uses their observed paths and rounded totals. Thus concatenating these blocks induces the same law as choosing each episode from its chronological history. The remaining episodes use the last design. Including those episodes, summing the geometric bounds gives regret at most $2^{28}H\sqrt{DKL}+10B^{104}$ on the success event. For example, an epoch after the first charges at most $26TE_0+B^{12}$. Its incoming allowance is at most $4\cdot 2^{18}H\sqrt{DL/T}$. The lengths double, so the sum of their square roots is at most $4\sqrt K$. Charge the first epoch at most $3HB^{100}$. For the tail after at least two epochs, charge at most $6T$ episodes at gap at most nine times the incoming allowance of the last completed length $T$. Its coefficient is bounded by $54\cdot4\cdot2^{18}$. Together these are below $2^{28}$. With zero or one completed epoch charge the first block triple and its possible tail at most $9HB^{100}$. There are at most $L$ epochs, so all additive charges fit in $10B^{104}$.

**General reward laws.** The estimates above can be read directly using conditional expectations for bounded rewards. The formal proof first treats finite support. To see why the extension allows atoms, fix $K$ and the finite set of paths and bins. Keep the bin rule fixed. For each row, with all other laws held fixed, its mean and the probabilities of all bins on all paths are integrals of finitely many bounded measurable functions of that row's reward. Each stage-indexed row occurs at most once per path. Partition the joint range of these functions into small cubes, keep one representative per occupied cube and give it the cube's probability. Replace rows successively, choosing the cube size small enough that the total error is arbitrarily small. The conditional bin probabilities and means are then uniformly close.

This approximation passes to the finite transcript law by summing one-step errors. For a fixed transcript the chosen policies are unchanged. Their expected returns and the optimal value vary uniformly little with the row means. For a strictly failing transcript the score exceeds its bound by a positive margin. On a finite set of transcripts, the least such margin is positive whenever any failure occurs. This transfers the same failure bound in the limit, with no continuity assumption at a bin edge.

**Action coins.** Set

$$
 r=\left\lceil\log_2\big(64A(K+1)^3(H+1)^2 2^b\big)\right\rceil.
$$

For a cumulative probability $a/d$ use the integer cut $\lfloor 2^r a/d\rfloor$, computed by integer division. This rounds down on a mesh of $2^{-r}$ and keeps the endpoints fixed. Draw a fresh uniform $r$-bit integer and select the corresponding interval. Each row changes by at most $A2^{-r}$ in total variation. Couple the trajectories until the first disagreement. That happens with probability at most $KHA2^{-r}$. At any common history, another coupling within the next episode bounds the change in expected value by $H^2 A2^{-r}$. The total score allowance $KH^2 A2^{-r}$ is at most $1/32$. These charges fit inside the remaining failure budget and the stated prefix bound.

**Why a polynomial threshold works.** For $K\ge1$ the integer $L$ is at most $52+16D+b+16\log_2 K$. The accounting proof uses $\log_2 K\le 416K^{1/416}$ in a loose bound

$$
 B\le 2^{30}D(52+16D+b)\,416 K^{1/416}.
$$

The exponent $104/416=1/4$ lets $10B^{104}$ be absorbed by $\sqrt K$ as soon as $K\ge10^4[2^{30}D(52+16D+b)416]^{416}$. Since $b<x+1$ at $\alpha=\delta/2$, the polynomial $q$ in the theorem suffices. Also $L\le L_*$ and $1\le H\sqrt{DKL_*}$.

## A single finite-precision reading

Exact flooring is stronger than the ability to request a real number to a given precision. An atom might sit exactly on the grid. We can dispense with exact flooring.

Let $N=2^n$, $m=b+\lceil\log_2 K\rceil$ and $M=2^m$, using $\alpha=\delta/2$. Request the total once at precision $n+m+2$ after the binary point. Clip the reported integer numerator $c$ to $[0,4NMH]$, so $\hat Y=c/(4NM)$ and $|\hat Y-Y|\le 1/(4NM)$. A signed approximation within one unit before clipping suffices. Draw a fresh uniform integer $J$ from $0,\ldots,M-1$ and pass the learner only the bin

$$
 \left\lfloor N\left(\frac{\hat Y}{2}+\frac{J}{2NM}\right)\right\rfloor
 =\left\lfloor\frac{c+4J}{2^{m+3}}\right\rfloor.
$$

The implementation uses integer addition and a right shift. The learner divides the bin by $N$ in its arithmetic.

For comparison define synthetic rewards by halving the original rewards and adding $J/(2NM)$ to the first one. The independent shift can equivalently be sampled after the episode. The synthetic rewards remain conditionally independent in $[0,1]$. Every policy's value is halved plus the same $(M-1)/(4NM)$, so every gap is halved. The ideal synthetic bin uses $Y$ in place of $\hat Y$.

For a fixed true total $y$, the $M$ ideal floor arguments have spacing $1/(2M)$ and lie in a span shorter than $1/2$. The approximation can move any argument by at most $1/(8M)$. Only an argument that close to an integer can change bins. At most one shift qualifies, even including both endpoints of the error interval. The mismatch probability in an episode is at most $1/M$. This argument works for a fixed measurable approximation rule, even one indexed by the shift. Integrating over the rewards and paths gives the same bound at every common history. Over $K$ episodes the failure probability can increase by at most $K/M\le\delta/2$. On a matching transcript the real regret is twice its synthetic counterpart. Applying the prefix bound at confidence $\delta/2$ proves the theorem.

## Why the entire learner runs in polynomial time

Here is a bit-time implementation of the specified decisions. This part of the proof uses the exact rational linear programming theorem. Lean checks the decision law, the count for the stated schedule, and a bound on the coordinates returned by the canonical optimizer. The correspondence between that law and the following evaluation strategy, including intermediate bit lengths, is a written argument.

### Inputs and episode order

Index the states, actions and flow variables by consecutive integers in fixed orders. Take the confidence input to be the integer $b=\lceil\log_2(2/\delta)\rceil$. Only this integer enters the algorithm. Equivalent confidence levels in the same dyadic interval lead to the same rule. Computing this integer for a binary rational confidence takes polynomial time in its encoding length. For the complexity claim we use the confidence exponent as input, so the bound is independent of the encoding length of an arbitrary real parameter.

The observation interface supplies a fixed measurable reading at the requested precision. The clipped numerator has at most $n+m+3+\lceil\log_2(H+1)\rceil$ bits. A total supplied exactly can be reported to this precision. Generation of the environment's states and rewards is external. The learner pays for reading the labels, reading this one number and doing its own processing. It uses $m$ fresh bits for the shift and $r$ per action. The shift and interval tests work on integers. There is no rejection sampler.

Use reduced rational numbers with positive denominators, or vectors with the common denominators specified below. Bit lengths, shifts and comparisons give ceilings of binary logs of positive integers. The first tentative block length $B^{100}$ has $O(1+\log B)$ bits. Test the remaining budget before allocating any block. Every executed $T$ is at most $K$. The next tentative length is at most $2K$ after an execution. Compute the allowance by finding the least integer $e$ such that

$$
 2^{2e}T\ge 2^{36}H^2DL.
$$

Clear dyadic denominators for negative $e$. A search from $-\lceil\log_2(K+1)\rceil$ through $18+\lceil\log_2(HDL+1)\rceil$ covers the answer. Exact comparisons include equality. Thus all allowances and caps have polynomial bit length.

### A bound independent of earlier optimizers

The following calculation applies to **every** well-formed history. Put $F=8HDT$. The fit iterates after $j$ updates admit the common denominator $(j+1)!$ by multiplying the step denominators. The empirical gradient can use denominator $T2^n(j+1)!$. It is a sum of $T$ terms computed from bounded predictions and observations. Thus scanning the $D$ binary features of every path in each iteration takes polynomially many operations on integers of polynomial length.

The residuals in block three admit denominator $2^n(F+1)!$. Each positive count divides $T!$. The two conditional means, their difference, clipping, and addition of the fit to form $\tilde r$ can all use denominator $2^n(F+1)!T!$. Each successor probability can use denominator $T!$, including the public anchor at zero visits. A backward step multiplies a common denominator by at most another $T!$, since candidates for the maximum can be put over that denominator before comparison. The score vector therefore admits the common denominator

$$
 Q_g=2^n(F+1)!(T!)^{H+1}.
$$

Its coordinates are in $[0,8H^2]$. Both numerator and denominator lengths are polynomial because $\log_2(t!)\le t\log_2(t+1)$ and $F\le8HDK$. Earlier planning results influence which data arrive. Only the observations in the last two blocks enter this arithmetic, so the denominator bound starts afresh at each epoch.

### Linear programs and ties

Write $J_f=(H-1)S^2A$ and $p=S+D+J_f$ for the number of successor variables and total number of flow variables, respectively. With equalities written as pairs, a program has at most

$$
 p+2S+2J_f+2(1+(H-1)SA+HS)+1
$$

base inequalities. The successor variables disappear for $H=1$. The feasible set is bounded by flow conservation even on a history where the confidence intervals miss the truth. All coordinates lie in $[0,1]$ whenever feasible.

A clipped box endpoint in (2) can use denominator $t(10^4H)(1+n_i)$ where $t=n_i$ for a nonempty row and $t=1$ otherwise. The design model uses point intervals at the empirical frequencies. All count weights, caps and score coefficients have the polynomial lengths established above. Let $u_0\ge1$ bound the base coefficients' and right-hand sides' bit lengths, including their denominators.

Use the following classical theorem. A deterministic algorithm on binary rational inequalities with a bounded feasible set can report infeasibility or return a rational maximizer of a rational linear objective in time polynomial in the input length. It applies also to lower-dimensional polytopes and a zero objective. See [Khachiyan (1980)](https://doi.org/10.1016/0041-5553(80)90061-0) and [Karmarkar (1984), §1.6](https://www.stat.uchicago.edu/~lekheng/courses/302/classics/karmarkar.pdf#page=5) on exact recovery and [§5](https://www.stat.uchicago.edu/~lekheng/courses/302/classics/karmarkar.pdf#page=13) on reduction to canonical form. This theorem is the external algorithmic input to the proof.

For each requested objective, extend by zeros on the unused coordinates, solve, and add an equality fixing its optimal value. Then maximize each of the $p$ coordinates in order, fixing its optimum after each solve. A final zero-objective solve returns the unique locked vector. An infeasibility report stops the chain immediately. There are at most $p+2$ calls. At each stage the optimizers form a face of the preceding polytope, hence a face of the base polytope. The final singleton is a vertex. Every nonempty intermediate face also contains an original vertex, by continuing the coordinate maximizations.

To bound a base vertex, clear denominators separately in each base row. Integer entries have magnitude at most $2^{(p+2)u_0}$. At a vertex the active normals span all $p$ dimensions. Otherwise a small move in either direction along a common null vector retains feasibility and contradicts extremality. By Cramer's rule and the determinant expansion, a common denominator and all numerator magnitudes are bounded by

$$
 p!\,2^{p(p+2)u_0}\le 2^v,\qquad v=p(p+(p+2)u_0).
$$

The least common multiple of the reduced coordinate denominators divides this common denominator. This gives a way to construct a small common denominator without identifying the active constraints.

If objective entries have bit length at most $c_0$, the first optimal value has a representation of length $O(v+pc_0+p+1)$. Evaluate it at an original vertex with the product of the objective denominators and the common vertex denominator. Each later optimal value is a coordinate of some original vertex. These length bounds apply to the reduced fractions even when the primitive optimizer returns a different point on the face. The primitive runs in polynomial time, so its own output can be reduced in polynomial time. Each new equality adds two inequalities. The input to every primitive solve stays polynomial in the base length, $p$, and $c_0$.

### Iterations and chronological evaluation

Calibration objectives have denominators at most $T+1$. In design put $s=B^{15}\le T$ and $d_0=2T^2$. All base constraints stay fixed throughout this design. If the iterate has coordinates $u_i/Q_j$, its gradient has coordinates

$$
 \frac{TQ_j}{Tu_i+sQ_j}.
$$

The next vertex has common denominator $R_j\le2^v$, independent of the objective. Write its action coordinates as $z_i/R_j$. Updating a coordinate gives

$$
 \frac{(d_0-s^2)u_iR_j+s^2z_iQ_j}{d_0Q_jR_j}.
$$

Hence $Q_0\le2^v$ and $Q_j\le2^v(d_0 2^v)^j$. For at most $4T^3+1$ tests, coordinates and gradient entries have polynomial bit length. Sum the $D$ terms of the stopping test by clearing their denominators, which adds at most a factor of $D$ to the maximal term length up to the bits for summation. This proves the required bound on $c_0$ throughout. Normalization at positive mass divides integer numerators by their sum. At zero mass the chosen action is fixed.

The mathematical rule is a function on observed prefixes. Evaluate it in order as follows.

1. Cache the calibration counts and a bit recording whether all calibration queries so far succeeded. The next step makes at most one new query. Induction on the prefix shows the bit equals the success indicator of the recursive choice. The final bit already gives the success test for the design.
2. Solve the design initialization once when required. Test iterates in order from zero, retaining the current vector and the oracle answer used by that test. If the test fails, use the **same** answer for the update. By induction these are precisely the specified iterates, so the first successful index realizes the least-index rule.
3. Cache the resulting policy for both remaining blocks and any truncated tail. Compute the next score once using the observed batches. Even a fallback history has bounded counts and bounded recorded totals.

All inputs assembled this way are rational. Induction through these operations therefore selects the rational branch of the proof's solver specification. A rational number is determined by its real value. The uniqueness of the locked vector makes every exact choice of the primitive agree. This identifies the action probabilities and their rounded versions with the checked learner, without implementing any classical choice operation in the specification.

There are at most $T+4T^3+2$ requests for canonical optimizers per executed epoch. Since $\sum T\le K$, the total primitive call count is at most

$$
 (p+2)(4K^2+3)K.
$$

The remaining loops use polynomially many operations, all on polynomial-length operands, under the same bounds on unsuccessful histories. This proves the claimed total bit-time guarantee in $S,A,H,K,b$, including planning.

## Interpretation

The argument replaces a list of surviving policies with a constraint on the average of a learned nonnegative cost. Estimating that cost requires getting differences in expected return right. A large uncertainty about which step produced a reward can persist even when those differences are well determined. The theorem gives an asymptotic guarantee for finite tabular control with independent row rewards. The polynomial costs and startup threshold are extremely large. Neither a practical episode count nor a prediction for neural-network training follows from the bound.
