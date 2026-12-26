# When Broad-Initiation Eigenoptions Improve State–Action Coverage

**Question FRL-785** · Machado, Barreto, Precup, and Bowling, JMLR 24(80), §6.2 and Fig. 9. [Primary paper](https://jmlr.org/papers/volume24/21-1213/21-1213.pdf)

*Human technical review is pending. No priority claim is made.*

## Abstract

On a stochastic two-action path with drift toward its center, the uniform primitive walk has exponential state–action covering length. The two signed options from the leading nonconstant right eigenvector of the successor representation reduce it to linear in primitive time, while the first bidirectional pair of covering options leaves it exponential. On a path with $r$ such wells, any collection of point options with fewer than $r$ distinct initiation states leaves a well without an available option. Two sweeps initiated at the $r$ centers suffice. These separations use primitive samples obtained during option execution. A three-action path shows that broad deterministic options can make primitive action coverage exponentially slower, and a two-action path-and-lock family shows that many leading spectral modes can miss every advancing lock action. For a fixed option set, an avoidance-matrix criterion characterizes polynomial decision coverage. The sufficient conditions and counterexamples explain which option properties affect that criterion.

## 1. Setup, Notation, and Lean Declaration Map

### 1.1 Environments, clocks, and credit

Let $M$ be a communicating finite MDP with $S$ states, $A$ primitive actions per state, and transition law $P$. The primitive reference kernel is $P_u=A^{-1}\sum_a P(\cdot\mid\cdot,a)$ and its successor representation is $\Psi_\gamma=(I-\gamma P_u)^{-1}$ for $0<\gamma<1$. When we use a combinatorial Laplacian, its graph has an undirected unweighted edge between distinct states if at least one directed transition has positive probability.

An option has an initiation set $I_o$, an internal Markov policy, and a stopping rule. It takes at least one primitive step, with termination checked on arrival. A hard termination set $T_o$ stops the option with certainty. A deterministic termination rule stops exactly on $T_o$. An interruptible rule also stops on each other arrival with an independent probability $\beta$. An option is proper if it has finite expected duration from each permitted start. It is hard-proper if it is proper with $\beta=0$. Broad initiation means $I_o=\mathcal S\setminus T_o$, the all-nonterminal convention in the source. At each decision epoch, literal uniform selection chooses among the $A$ primitives and the options available at the current state. A weighted variant gives each primitive weight $1$ and each available option weight $\omega>0$.

Intra-option credit records every executed primitive pair $x=(s,a)$. Decision-only credit records a pair when the controller directly selects its primitive action. For either convention, let $\tau_x^{\rm dec}$ be the first epoch in which $x$ is credited and $\tau_x^{\rm prim}$ the corresponding primitive step. Starts are at decision states. With $\mathcal X=\mathcal S\times\mathcal A$, define

$$
L_b=\min\{t:\ \forall s_0,\ \forall x\in\mathcal X,\ \Pr_{s_0}(\tau_x^b\le t)\ge1/2\},
\qquad
C_b=\min\{t:\ \forall s_0,\ \Pr_{s_0}(\forall x\in\mathcal X:\tau_x^b\le t)\ge1/2\},
$$

where $b$ denotes the clock. The frozen catalog question uses $L_b$. Liu and Brunskill, Definition 1, use a joint event covering every state–action pair from any start. Their primitive process starts from a pair. For a prescribed initial primitive action, one extra step suffices to pass from that convention to a fresh decision start in our bounds. Machado et al. §6.2 pose a qualitative improvement conjecture. The explicit exponential-to-polynomial target and option budget are the catalog's formulation. [Liu and Brunskill, EWRL 2018](https://arxiv.org/pdf/1805.09045) · [Machado et al., §6.2](https://jmlr.org/papers/volume24/21-1213/21-1213.pdf#page=19)

### 1.2 Clock and joint-event conversion

Write $D=\max(1,\bar D)$, where $\bar D$ is the largest expected option duration over permitted starts. For a fixed stationary selection rule,

$$
L_{\rm dec}\le L_{\rm prim}\le \lceil 8D L_{\rm dec}\rceil,\qquad
C_{\rm dec}\le C_{\rm prim}\le \lceil 8D C_{\rm dec}\rceil,\qquad
L_{\rm dec}\le C_{\rm dec}\le \lceil\log_2(2SA)\rceil L_{\rm dec}.
$$

For the marginal upper bound, two blocks of $L_{\rm dec}$ decisions fail to visit a fixed pair with probability at most $1/4$ by conditioning at the intermediate decision state. The expected primitive cost is at most $2D L_{\rm dec}$. Markov's inequality bounds the probability of cost exceeding $8D L_{\rm dec}$ by $1/4$. The joint clock inequality uses the same argument with success in an entire block defined as covering all pairs. To convert marginal to joint coverage, each fixed pair is missed with probability at most $2^{-j}$ after $j$ decision blocks. A union bound takes $j=\lceil\log_2(2SA)\rceil$. A deterministic duration bound $D_{\max}\ge1$ improves either primitive upper bound to $D_{\max}$ times its decision counterpart. The lower clock inequalities follow pathwise, and an upper bound $H$ on all expected marginal hitting times in either clock gives $L_b\le\lceil2H\rceil$.

### 1.3 Map to Lean declarations

The Lean artifact is in namespace $H16\_10$. Its covering length is marginal and uses a natural-valued infimum with finiteness hypotheses. The process constructions, couplings, and PAC interpretation below are mathematical arguments in the manuscript. [Formal scope audit](review/scope.md)

| Manuscript result | Lean declaration | Formal component |
| --- | --- | --- |
| Clock conversion | **lemma1_clock_equivalence** | Marginal inequalities given survival and coupling hypotheses |
| Birth–death spectral calculation | **lemma2_bd_intertwining**, **lemma2_sr_monotonicity** | Difference identity, weighted balance, strictly monotone eigenmode, its resolvent mapping, and the common sign of eigenvector differences at that eigenvalue |
| Center and sawtooth paths | **theorem1a_center_attractor**, **theorem1b_sawtooth_separation** | Concrete birth–death modes, gambler's-ruin algebra and conditional survival bounds, and the untouched well |
| Coverage conditions and repeated visits | **theorem2a_literal_sufficient**, **theorem2b_interruptible_and_scaled**, **corollary2c_azuma_hoeffding_pac** | Likelihood ratios, scalar success probabilities, Hoeffding MGF and failure-bound arithmetic |
| Reset, spectral and termination obstructions | **theorem3a_teleportation_barrier**, **theorem3b_decoy_flower_lock_constancy**, **theorem3c_comb_termination_dichotomy** | Distance-stratum matrix bounds, spectral and Bellman row identities, deterministic cycle obstruction, and conditional median bounds |
| Center initiation budget | **theorem4a_initiation_phase_transition** | Cardinality and survival reductions |

## 2. Exponential Separation on Birth–Death Paths

### 2.1 The leading nonconstant mode and its option policy

In an irreducible birth–death chain on $0,\ldots,n$, let $p_i=P_u(i,i+1)$ and $q_i=P_u(i,i-1)$. Reflect at the ends. Detailed balance with weights $\nu(i+1)=\nu(i)p_i/q_{i+1}$ yields a similar real symmetric irreducible tridiagonal matrix. Its eigenvalues are simple since an eigenvector is determined by its first coordinate and the tridiagonal recurrence. Let $(Dv)_i=v(i+1)-v(i)$. Row subtraction gives

$$
D(I-P_u)=B D,\qquad
(Bx)_i=(p_i+q_{i+1})x_i-p_{i+1}x_{i+1}-q_i x_{i-1}
$$

with the missing end terms omitted. The kernel of $D$ is the constant space, and $D$ is onto. Thus $B$ has the eigenvalues $1-\lambda$ for the nonconstant modes of $P_u$. For a large enough real $c$, $cI-B$ is nonnegative and irreducible. Its Perron vector is strictly positive and belongs to the smallest eigenvalue of $B$. Therefore the right eigenvector of the second-largest eigenvalue of $P_u$ is strictly monotone up to sign. The resolvent preserves eigenvectors and their order since $\lambda\mapsto(1-\gamma\lambda)^{-1}$ increases on $[-1,1]$. For a known related monotonicity result, see Chen and Saloff-Coste, Lemma 2.1. [Spectral Computations for Birth and Death Chains](https://arxiv.org/pdf/1305.0353)

Monotonicity of the potential alone does not identify the discounted eigenoption's policy. Let $e$ be a strictly increasing potential. With intrinsic discount $\alpha\in(0,1)$, the stopping Bellman equation for the return $V$ of $e(s')-e(s)$, in the variable $W=e+V$, is

$$
W(s)=\max\{e(s),\ \max_a E_a[(1-\alpha)e(S')+\alpha W(S')\mid s]\}.
$$

In the path constructions below, the right action strictly first-order stochastically dominates the left action at each $s<n$. Its rows, with an absorbing row substituted at $n$, are stochastically nondecreasing in $s$. The upper endpoint has $W(n)=e(n)$ since all potential values are at most $e(n)$ and stopping attains it. Starting value iteration from $W=e$, the weighted function $(1-\alpha)e+\alpha W$ is strictly increasing whenever $W$ is nondecreasing. The right action therefore maximizes the continuation value, and the Bellman maximum preserves monotonicity. Contraction gives the same conclusion at the fixed point. Following the right action until first hitting $n$ has finite mean duration. Its transformed return converges to $e(n)$ as $\alpha\uparrow1$ by the discounted telescoping formula and dominated convergence. Every nonterminal continuation value is consequently positive for all discounts sufficiently close to one on the fixed finite chain. The positive option uses the right action at each $s<n$, with $T_+=\{n\}$. Reflection yields the corresponding result for $-e$ and the left action. The intrinsic discount threshold may depend on the chain. It is distinct from the SR discount and the task discount.

### 2.2 A center-attractor path and the first pair of covering options

Let $n=2m$, $m\ge2$, and fix $p\in(1/2,1)$. On the right side of the center $m$, the right action moves right with probability $p$ and left otherwise, while the left action moves left deterministically. Reflect at $n$ by clipping the outward destination. On the left side use the reflected law with the action names exchanged. At the center, each action moves one step in its named direction with probability $p$ and holds otherwise. These rows have the two stochastic-order properties of §2.1. At the transition from the center to its right neighbor, for example, the right-action probability of exceeding the center is $p$ in both rows, and the right neighbor's outward destination is larger. The remaining row comparisons follow from the deterministic inward moves, adjacent outward rows with identical $p$, and reflection.

**Theorem 1A.** Under literal uniform selection and intra-option credit, with $\rho=(2-p)/p$,

$$
L_{\rm prim}(M,\emptyset)=\Theta(\rho^m),\qquad
L_{\rm dec}(M,\{o_+,o_-\})\le16,\qquad
L_{\rm prim}(M,\{o_+,o_-\})=O(S/(2p-1)).
$$

The first bidirectional pair of point-initiation covering options satisfies $L_{\rm dec}\ge \rho^{m-1}/2$, hence also $L_{\rm prim}\ge \rho^{m-1}/2$. For fixed $p$, the corresponding joint upper and lower comparisons remain polynomial and exponential respectively.

*Proof.* At interior distances $1,\ldots,m-1$ from the center a uniform primitive choice steps outward with probability $p/2$ and inward with probability $1-p/2$. Starting one step from the center, escape to the endpoint before return has probability

$$
h_m(1)=\frac{\rho-1}{\rho^m-1}
\le \rho^{-(m-1)}.
$$

Indeed $h_m(i)=(\rho^i-1)/(\rho^m-1)$ solves the two-point harmonic equation. Starting at the center at most $t$ excursions can begin in $t$ steps. The union bound gives the lower median bound for a pair at an endpoint. Conversely, the inward drift gives an expected $O(m)$ time to reach the center from any start. A center cycle waits for a departure, takes an excursion, and returns to the center. The wait and subsequent return from distance one have bounded mean for fixed $p$, including the reflecting endpoint. For a pair off the center, the probability of taking the target side, reaching its state, then choosing its action before the cycle ends is at least $h_m(1)/4$. At the center, each particular action has probability $1/2$ on the next step. Summing expected cycle costs conditional on starting each cycle gives worst-pair expected time $O(m+\rho^m)$.

For the option upper bound, the right policy has displacement at least $2p-1$ in conditional expectation before hitting $n$. Summing expected stopped increments gives expected duration at most $n/(2p-1)$. The left direction has the same bound. Consider a right-action target in $s<n$. From any start other than $0$, selecting the left option takes the process to $0$ in one decision and has probability at least $1/4$. Selecting the right option there has probability $1/3$ and visits $(s,\mathrm{right})$ with probability one by the nearest-neighbor property. From $0$ the second choice alone suffices. For $(n,\mathrm{right})$, first reach $n$ by the right option when needed and then select the primitive right action. Reflection handles left-action targets. Thus every two-decision block succeeds for a fixed pair with conditional probability at least $1/12$. After eight blocks the failure probability is at most $(11/12)^8<1/2$. Apply §1.2 for primitive cost.

For a joint upper bound specific to these sweeps, first call the left option to reach $0$ if needed. At $0$ select Left and require that it holds at $0$. Sweep right to $n$, select Right there and require that it holds at $n$, then sweep left. The two holds occur with probability $p$ each. This credits every pair in at most five decisions with probability at least $p^2/324$ uniformly from any decision start. Repetition gives $C_{\rm dec}=O(1)$ and §1.2 gives $C_{\rm prim}=O(S/(2p-1))$ for fixed $p$. The two-action global sweeps on the multiwell path have the same joint bound.

The state adjacency graph is a path even though the primitive transition weights are biased. The combinatorial Fiedler vector is $-\cos(\pi(s+1/2)/S)$ and has its unique extrema at the endpoints. With this convention the two point options start at the endpoints, and no option is available from the center before the first hit of an endpoint. The same excursion bound applies. For the symmetric normalized Laplacian, the second eigenvector is proportional to $\sqrt{d_s}\cos(\pi s/n)$, where $d_s$ is the graph degree. Its extrema can be the first interior vertices. They are always at distance at least $m-1$ from the center, giving the same exponential order by the excursion argument with barrier width $m-1$. $\square$

### 2.3 Multiple wells and the minimum initiation budget

**Theorem 1B and Theorem 4A.** Concatenate $r\ge2$ center-attractor wells of width $2w$ with $w\ge2$, centers $c_j=(2j+1)w$ and ridges $b_j=2jw$. The state space has size $S=2rw+1$. The well interior consists of $b_j+1,\ldots,b_{j+1}-1$. At each interior ridge the right and left actions move deterministically in the named direction. At the two boundary ridges use the clipped transition rules of §2.2. The same two signed SR eigenoptions satisfy $L_{\rm dec}\le16$ and $L_{\rm prim}=O(S/(2p-1))$.

For any options with initiation union $U$ of size less than $r$, one well interior does not intersect $U$. From its center no option is available before hitting either ridge. Hence

$$
L_{\rm prim}\ge L_{\rm dec}\ge \rho^{w-1}/2.
$$

This includes every collection of fewer than $r$ point options, whatever their internal policies. The stochastic-order comparison remains valid across each ridge since its right action moves deterministically to the next well's left side, whose first right-action row continues deterministically toward that well's center. For any fixed exponent $c$, one can take $r$ of order $\log^{c+1}S$ along a family with $w=\Theta(S/r)$. Every budget $O(\log^c S)$ of point options then faces a superpolynomial lower bound $2^{\Omega(S/\log^{c+1}S)}$. For fixed $r$ and $w\to\infty$, the lower bound is $2^{\Omega(S)}$ for budgets below $r$.

There is an option set with exactly $r$ distinct initiation states and $L_{\rm prim}=O(S)$ for fixed $p$. Give both sweeps initiation set $\{c_0,\ldots,c_{r-1}\}$ and keep their endpoint stopping rules. Starting anywhere, the primitive walk reaches a well center in expected time at most $w/(1-p)$ by drift of distance to the nearest center, including at the ridges. For a right-action target $s$ with $c_0\le s<n$, attempt the left option from the first center, walk from the left endpoint to $c_0$, and attempt the right option. The two selections have probability $1/4$ each. For $s<c_0$ the intervening primitive passage visits $s$ at a decision and samples either specified action with probability $1/2$ at the first visit. The right-end passage from $n$ to $c_{r-1}$ similarly handles the pair $(n,\mathrm{right})$. Reflection handles left-action targets. Define a trial to end on failure of a required option selection, after the selected action or option finishes, or on completion of the witness sequence. Its expected cost is uniformly $O(w/(1-p)+S/(2p-1))$ and its conditional success probability is at least $1/16$. Summing the costs and applying Markov's inequality proves the claim. This is an optimal initiation **budget** on the family when $\rho^{w-1}$ is superpolynomial. Success at size $r$ depends on the locations and policies.

### 2.4 A separation under online ε-greedy sampling

At every decision epoch let a fresh exploration coin have probability $\epsilon>0$, followed on exploration by literal uniform selection. The two-choice construction in §2.2 succeeds with probability at least $\epsilon^2/12$ in each two-epoch block, even if the primitive exploit choices depend on the full history. Option durations are uniformly bounded in mean, so the marginal primitive bound is $O(S/((2p-1)\epsilon^2))$ by the same conditional-block and cost argument. The result applies to off-policy primitive Q updates while carrying out the sweeps.

For a matching sampling obstruction on the same paths, give the primitive action pointing away from the center reward $-1$ in each well interior away from its center. Give all other actions reward zero. Start Q at zero and break ties in favor of an inward action at those interiors. With usual convex-combination Q updates, the maximum Q value at every state remains zero: an action with reward zero always retains value zero, and an outward action retains a nonpositive value. Before any option is available, exploitation in the relevant well points inward. In each excursion, the probability of an outward move at a positive interior distance is at most $p/2$. The increasing harmonic function $h_w$ for the uniform primitive walk is then a supermartingale up to hitting the center or ridge. Optional stopping for the bounded function, or stopping at a time cap and then letting the cap increase, bounds escape probability by $h_w(1)$. The same argument with $m$ applies to the center path and its endpoint-initiated comparators. The resulting exponential sampling lower bounds are for these specified rewards, initialization, and tie-breaking. They measure uniform visitation, which can be demanding even when finding a near-optimal policy is easy for a particular reward.

## 3. Sufficient Conditions and Sampling Guarantees

### 3.1 An exact criterion for a fixed option set

For a target pair $x$, let $Q_x(u,v)$ be the probability that, from decision state $u$, one epoch ends at $v$ without crediting $x$. With either credit rule,

$$
\Pr_u(\tau_x^{\rm dec}>t)=(Q_x^t\mathbf 1)_u.
$$

For fixed proper options on a communicating finite MDP with positive selection probability for every primitive, there is a uniformly positive chance of visiting $x$ within a finite window. From any state one can follow a primitive path to the target state and select the target action. Thus $Q_x$ is transient. Let $\rho_x$ denote its spectral radius and $N_x=(I-Q_x)^{-1}$. Put $H=\max_x\|N_x\|_\infty$ and $G=\max_x(1-\rho_x)^{-1}$. Expectation is the sum of survival probabilities, so $H$ is the worst expected marginal decision hitting time. The block survival bound and Markov's inequality give

$$
L_{\rm dec}/2\le H\le 2L_{\rm dec}.
$$

For the lower bound $G\le H$, a nonnegative Perron vector of $Q_x$ is an eigenvector of $N_x$ with eigenvalue $(1-\rho_x)^{-1}$. For the upper bound, $N_x(u,v)$ is the probability of ever visiting decision state $v$ before absorption in the chain killed on credit, multiplied by $N_x(v,v)$ by first-hit conditioning. Hence $\|N_x\|_\infty\le\operatorname{tr}(N_x)\le S/(1-\rho_x)$, since each eigenvalue of $N_x$ has modulus at most $(1-\rho_x)^{-1}$. Together, $G\le H\le SG$.

Across any family, polynomial decision coverage is equivalent to a polynomial bound on $G$. With polynomial $D$, the same equivalence holds on the primitive clock. The matrices encode both selection availability and intra-option execution. This is a criterion for given options and a fixed controller. The SR spectrum alone does not identify their avoidance matrices.

### 3.2 A literal-uniform coverage condition

**Theorem 2A.** Let $k\ge1$ proper deterministic-termination broad options have union of termination states $T$. Let $H_T$ be the maximum expected decision hitting time of any specified $t\in T$ from any decision state. For instance, a singleton-target option available everywhere else yields $H_T\le A+k$ when each target has such an option. For each pair $(s,a)$, require at least one of the following.

1. From an anchor $t\in T$ some available option credits $(s,a)$ internally with probability at least $\eta>0$.
2. From an anchor $t\in T$ the uniform primitive walk first reaches $s$ within $R$ steps with probability at least $\delta_R>0$.

With $q=\min\{\eta/(A+k),\delta_R(A/(A+k))^R/(A+k)\}$, the bound is $L_{\rm dec}\le\lceil 2(H_T+R+1)/q\rceil$. If only one channel is needed, use its corresponding positive term for $q$. The primitive bound follows from §1.2. In particular, for polynomial $A+k,H_T,D,\eta^{-1},\delta_R^{-1}$, it suffices that $R\log(1+k/A)=O(\log(SA))$ with $R$ polynomial. The stronger condition $R=O((A/k)\log(SA))$ implies the radius requirement.

*Proof.* The first channel pays at most a factor $A+k$ to call its option. For the second, prescribe a primitive first-hitting path of length $\ell\le R$, then the action $a$. Relative to the uniform primitive path law, the path likelihood is multiplied by $\prod_{i<\ell} A/(A+|\mathcal O_{s_i}|)$, and the final action costs at most another factor $A+k$. Sum over disjoint first-hitting paths. From any state a trial waits for the anchor, then runs the witness for at most $R+1$ decisions. Given any past history at its start, its expected cost is at most $H_T+R+1$ and success probability at least $q$. Therefore the expected total until a successful trial is at most $(H_T+R+1)\sum_{i\ge0}(1-q)^i$. This conditional-cost proof permits dependence between duration and success. $\square$

### 3.3 Interruptions or reduced selection weights

**Theorem 2B.** Suppose the options are hard-proper. For each anchor $t\in T$, one specified option is available at every $s\ne t$ and, when invoked there without interruption, terminates at $t$ with probability at least $\rho_0>0$. A singleton hard target with broad initiation satisfies this with $\rho_0=1$. Let $\bar D$ be the mean-duration bound without interruption.

1. Suppose every target state $s$ is either an anchor or occurs on an option path from an anchor, at a positive arrival time at most $B$, with probability at least $\eta>0$. With $M=\max(2,B,\lceil2\bar D/\rho_0\rceil)$ and interrupt probability $1/M$, $L_{\rm prim}=O((A+k)^3MD/(\eta\rho_0))$ even with decision-only credit.
2. Suppose every state can be reached by a primitive uniform walk from some anchor in expected time at most $H_B$. Set $H=\max(1,\lceil H_B\rceil)$ and give each option weight $\omega=A/(2kH)$. Then $L_{\rm prim}=O(AD(kH/\rho_0+H))$ with decision-only credit.

*Proof.* For (1), the specified option reaches its anchor within $M$ steps without interruption with probability at least $\rho_0/2$ under the original option law, by Markov's inequality on duration. Given such a trajectory it survives the preceding interruption checks with probability at least $(1-1/M)^{M-1}\ge1/4$. This gives $H_T\le8(A+k)/\rho_0$. For a non-anchor state, selecting its witness option, surviving until arrival and stopping there, then selecting the target action at the next decision has probability at least $\eta/[4(A+k)^2M]$. An anchor state itself needs only the direct primitive selection. Every trial costs at most $H_T+2$ expected decisions. Early stopping does not raise the duration bound. Apply the trial argument and §1.2.

For (2), the total option probability is at most $1/(2H+1)$, the probability of each primitive is at least $2/(3A)$, and a particular available option is selected with probability at least $1/(3kH)$. Thus $H_T\le3kH/\rho_0$. A suitable primitive walk hits the target state by $2H$ steps with probability at least $1/2$. Under weighted sampling, the likelihood ratio for following these primitive paths is at least $(1-1/(2H+1))^{2H}\ge1/4$. Include the final action to get success probability at least $1/(12A)$ per trial. Its expected length in decisions is at most $H_T+2H+1$. $\square$

### 3.4 Simultaneous sample counts and a PAC interpretation

**Corollary 2C.** For the stationary exploration controller, $\lceil4m+8\ln(SA/\delta)\rceil$ blocks of $L_{\rm dec}$ decisions provide at least $m$ samples of every credited pair with probability at least $1-\delta$. This follows by setting $X_i$ to the indicator of a fixed pair's visit in block $i$. Its conditional mean is at least $1/2$. The centered increments have conditional range of width one. If $K=\lceil4m+8\ln(SA/\delta)\rceil$, fewer than $m$ hits implies a centered sum less than $-K/4$. The conditional Hoeffding MGF bound gives failure probability at most $e^{-K/8}$, and the union bound applies to all $SA$ pairs. Their total primitive cost has mean at most $DKL_{\rm dec}$, and a deterministic duration bound multiplies the decision budget by that bound.

For broad Markov options, suppose the same $D$ bounds residual expected duration from every state where an option can be active. Iterated conditional Markov bounds give a duration tail at most $2^{-j}$ at time $j\lceil2D\rceil$, so a union bound over the $KL_{\rm dec}$ calls supplies a primitive budget with only logarithmic confidence overhead. Without this residual hypothesis or a deterministic duration bound, the mean alone gives the Markov high-probability budget $DKL_{\rm dec}/\delta$ at additional failure probability $\delta$.

For a discounted tabular MDP with bounded rewards, the visit guarantee can be used by collecting the first $m$ transitions per pair, estimating its mean reward and transition law, and planning in the resulting primitive model. To see the sample dependence, pre-generate an independent stack of transition and reward draws for each pair. The first $m$ entries concentrate by the bounded-variable Hoeffding bound regardless of when the controller uses them. On the intersection with the visit event, all sample means are available. For example, with rewards in $[0,1]$ and task discount $\gamma_{\rm task}<1$, simultaneous coordinate errors at most $\eta_R$ for rewards and $\eta_P/S$ for transitions bound the error in any policy value by $\eta_R/(1-\gamma_{\rm task})+\gamma_{\rm task}\eta_P/(1-\gamma_{\rm task})^2$ in sup norm. This follows by subtracting the two Bellman equations and taking a sup norm. The empirical optimal policy has regret at most twice this bound by comparing the true and empirical optimal policies. Taking $m$ polynomial in the stated errors and $S$, with logarithmic dependence on $SA/\delta$, establishes a PAC exploration-then-planning guarantee under the stated primitive-cost conditions. The empirical fixed-learning-rate ε-greedy Q-learning curve in Machado et al. and the convergence rates for other Q schedules are separate questions. [Even-Dar and Mansour, Learning Rates for Q-learning](https://jmlr.org/papers/v5/evendar03a.html)

## 4. Coverage Obstructions

### 4.1 Frequent resets and missing primitive actions

**Theorem 3A.** Consider proper deterministic-termination broad options, selected with literal uniform weights. Let $T$ be the union of hard termination states. If no option executes action $a$ at state $s$, and the directed primitive distance $d(T,s)$ is at least one, then

$$
L_{\rm dec}\ge \tfrac12(1+k/A)^{d(T,s)}.
$$

Starting in $T$, every option call ends in $T$. For a visit at a specified decision, the last $d-1$ moves leading into $s$ occurred outside $T$ and used primitives, since the process cannot climb from $T$ to $s$ in fewer than $d$ primitive moves. At each such outside decision the primitive probability is $A/(A+k)$, and the final primitive $a$ costs $1/(A+k)$. This bounds the per-decision event probability by $(A/(A+k))^d$. Union bound over candidate hit decisions. The conclusion also holds on the primitive clock and with intra-option credit.

On the reflected path with Left, Right and Stay, the unaugmented marginal primitive median is $\Theta(S^2)$. For the lower bound, start at $0$, stop at the far endpoint, and use the conditional increase of squared position of at most $2/3$ per step. For the upper bound, toward a fixed target the mean hitting time at reflected distance $j$ on a side of width $B$ is $(3/2)j(2B+1-j)$ by the nearest-neighbor recurrence. After a hit the probability of a requested primitive is $1/3$ and retries cost $O(S^2)$ in expectation. This primitive kernel satisfies $P_u=I-L_{\rm comb}/3$. Each sign of the first nonconstant mode gives the corresponding endpoint sweep, since continuing in the direction of the potential strictly improves each deterministic move away from the endpoint. Neither sweep uses Stay in an interior state. A Stay sample at a middle state consequently requires exponential time with the two options, with lower bound $\tfrac12(5/3)^{\lfloor(S-1)/2\rfloor}$. In this case two broad options make coverage exponentially slower.

### 4.2 Leading spectral modes can miss a combination lock

**Theorem 3B.** Take a hub, $r\ge3$ petals each of length $B\ge4$, and a lock of length $\ell\ge4$, for $S=1+rB+\ell$. At the hub one action enters the first vertex of a uniformly sampled petal and one enters lock state $1$. On each petal the actions go outward and inward with clipping at the tip and with the first inward move returning to the hub. On the lock they advance one step with clipping at $\ell$, or reset to the hub. Let $q_*=\lfloor B/3\rfloor$. For either the ordinary right-SR modes ordered by decreasing eigenvalue or the combinatorial Laplacian modes ordered by increasing eigenvalue, the first $k\le2(r-1)q_*$ signed nonconstant eigenoptions leave $L_{\rm dec}\ge2^{\ell-1}$ with intra-option credit. The lower bound holds for every fixed option weight and with background interruption.

*Proof.* For a right eigenvector of $P_u$ with eigenvalue $\lambda$, the lock rows are

$$
2\lambda v_d=v_{\min(d+1,\ell)}+v_h.
$$

Subtract adjacent rows starting at the end. If $\lambda\ne0$, all adjacent differences vanish, including at $\lambda=1/2$. When $\lambda\ne1/2$, their common value is $v_h/(2\lambda-1)$. To justify the ranking, the lock-constant subspace is invariant and $P_u$ restricted to it is the transition kernel on the graph with the lock lumped to one state. It is reversible by detailed balance along the petal edges, with hub-to-petal probability $1/(2r)$ and first-petal-to-hub probability $1/2$. On the quotient by the lock-constant subspace, adjacent lock differences shift to the preceding index with coefficient $1/2$ and the last difference maps to zero. This quotient is nilpotent, so the full spectrum is real and all eigenvalues above zero belong to the reversible restriction. The SR maps these by the increasing resolvent function.

For each $q=1,\ldots,q_*$ and each vector of petal coefficients with $\sum_{p=1}^{r}c_p=0$, set $v(p,j)=c_p\sin(\theta_q j)$ and set the hub and lock values to zero, with $\theta_q=(2q-1)\pi/(2B+1)$. The hub equation follows from the zero sum, the petal interior equation from the sine addition formula, and the tip equation from $\sin(\theta_q(B+1))=\sin(\theta_q B)$. These solutions give $r-1$ independent transition modes at $\cos\theta_q>1/2$ and Laplacian modes at $2(1-\cos\theta_q)<1$. In the symmetrized graph each lock vertex is adjacent to the hub and to its lock neighbors. A Laplacian eigenvector with eigenvalue $\mu<1$ satisfies $[(1-\mu)I+L_{\rm path}]v_{\rm lock}=v_h\mathbf1$. The operator is positive definite and sends a constant to $(1-\mu)$ times that constant. Hence every such mode is constant on the lock. These counts establish the cutoff even with ties and interleaved symmetric modes.

For the eigenoption derived from a potential constant at value $c$ on the lock, advancing has zero immediate intrinsic reward. Resetting has continuation value $b=v_h-c+\alpha V(h)$. The terminal lock Bellman equation gives $V_\ell=\max(0,b)$ because a positive value strictly exceeds $\alpha V_\ell$. Backwards through the lock one gets $V_d=\max(0,b)$ for every $d$. When $b>0$ resetting strictly wins and when $b\le0$ the stop rule applies. The conclusion also covers the continuation of a call that enters the first lock state from the hub.

No option can advance at any lock state. A primitive sample $(\ell,\mathrm{advance})$ from the hub therefore requires $\ell$ consecutive advancing primitive draws after entering the lock. Each has conditional probability at most $1/2$. The chance of that pair appearing by decision $t$ is at most $t\,2^{-\ell}$ by a union bound over its final draw. This proves the median lower bound. Eigenoptions are proper here: under a greedy stopping policy a closed recurrent class of active states would contain a state maximizing the potential within the class. Starting there, any discounted sum of potential differences along the closed trajectory is nonpositive by telescoping. That contradicts strictly positive continuation value at all active states. Finite expected termination now follows from finiteness of the chain. $\square$

With $B=4$ and $r,\ell=\Theta(S)$ along a family, the lower bound applies to a linear number of signed modes and is exponential in $S$. The primitive baseline is also exponential by the same consecutive-draw argument with no options. This refutes a universal collapse guarantee even among families with an exponentially hard primitive baseline. The calculation concerns right eigenvectors and the combinatorial Laplacian. Singular-vector options, normalized Laplacians on the lock graph, and adaptive changes to the reference kernel are outside its claim.

### 4.3 An optimal termination budget on a comb

**Theorem 3C.** Take a spine of $r\ge2$ states, each joined to an arm of length $\ell\ge2$. At a spine node the three actions move left, move right, or enter its arm, with reflection at the spine ends. At positive arm depth, one action steps outward with clipping at the tip and two actions move one step inward. If the hard termination union has cardinality less than $r$, hard-proper deterministic Markov options leave $L_{\rm dec}\ge2^{\ell-2}$ for any fixed positive selection weight and with arbitrary background interruption. With $r$ hard targets at the arm tips, one can achieve $L_{\rm prim}=O(r^3S^2)$ even with decision-only credit.

*Proof.* One arm is disjoint from the hard termination union. A hard-proper option cannot take an outward step at a reachable active state of that arm. Following its deterministic policy would either reach an outward self-loop at the tip or meet the first inward instruction, which pairs with the preceding outward instruction to form a two-cycle. Both violate hard-properness. Interrupted calls visit only a prefix of the hard policy's path and inherit this restriction.

Before hitting the tip, each primitive step in an excursion within that arm has conditional outward probability at most $1/3$. An option may enter the arm from the spine in its execution, but it then moves inward at its next internal step and cannot enter above depth one. Starting at the spine there is at most one entry into the arm **at a decision boundary** per epoch, and any tip hit must pass through a depth-one decision followed by progress using primitive actions. One can therefore count excursions initiated at depth-one decision states whose preceding decision was outside the arm. In each excursion, the distance process either takes a primitive step with outward probability at most $1/3$, or an option moves inward inside the arm until it stops or first hits the spine. If the epoch crosses the spine and returns to depth one, end the excursion when the spine is crossed and charge the possible new excursion to that epoch's ending decision. This can create at most one eligible start per epoch. The increasing harmonic function for drift ratio $2$ bounds escape from depth one before a return to the spine by $(2^\ell-1)^{-1}\le2^{-(\ell-1)}$. A union bound over eligible excursions up to decision $t$ yields the claimed median bound.

For the upper bound, use deterministic shortest-path policies to the $r$ tips, one option per tip with initiation everywhere else. Each tip is a singleton hard target. Every state occurs at positive time on a path from some tip to a different tip. In particular, a path joining the extreme tips covers the spine. Use Theorem 2B(1) with path and duration bounds at most $S$, $\eta=\rho_0=1$, and $M=2S$. $\square$

## 5. What the Comparisons Establish

Jinnai et al. apply the Fiedler heuristic to a virtual graph shortcut and bound the expected **state** cover time of the uniform neighbor walk on the augmented graph. Their printed Theorem 2 assumes a simple second eigenvalue. Theorem 1A compares uniform choices among primitives and available **executed options** and credits primitive **state–action** samples. On the biased path, symmetrization discards the probability weights that make initiation at the endpoints rare. The multiwell construction isolates the initiation-set budget even if point options are chosen by an oracle. These results use the objective and controller specified here. The graph-cover bound, single-edge nonmonotonicity, and the number of distinct termination states are separate questions. [Jinnai et al., Theorem 2](https://proceedings.mlr.press/v97/jinnai19b/jinnai19b.pdf#page=4)

The supplied NumPy suite uses finite-chain avoidance matrices and binary exponentiation without Monte Carlo. Its arithmetic uses float64, including a threshold tolerance and an exponent guard. The representative values illustrate the proofs and do not certify exact asymptotic constants. For example, at $S=25$ on the stochastic center-attractor path it reports marginal primitive lengths $177313$ for primitives, $195$ for the signed broad pair, and $146317$ for the two point options.

The constructive class, the initiation and termination budget examples, and the obstruction for many leading modes give explicit answers within the stated controller and representation choices. A classification from the unaugmented SR or Laplacian alone, guarantees for learning the options from interaction, and a general convergence rate for the adaptive Q-learning process remain open here. [Summary](summary.md) · [Formal scope](review/scope.md) · [Earlier work](review/literature.md) · [Worked examples](exercise.md)
