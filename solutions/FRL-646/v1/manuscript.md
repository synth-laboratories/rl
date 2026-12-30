# Learning a service schedule with linear dependence on the number of edges

## 1. Results

Suppose $N\ge2$ queues share $K$ servers through a bipartite graph $G$. Let $d_i$ count the neighbors of queue $i$, and put $M=\sum_i d_i$. We study both matchings and assignments that let several servers work on distinct jobs from one queue. Start empty and observe only the outcomes of attempted services, as well as the arrivals.

**The proposed answer to the slack question is linear, with no logarithm.** One policy uses no arrival rates, service rates, slack parameter or horizon. If a static randomized schedule can offer rates $r_i=\lambda_i+\sigma_i$, with $0\le\sigma_i\le1$, it satisfies, for all positive integer $T$,
$$
 \mathbb E\sum_i Q_i(T+1)^2+
 \sum_{t=1}^T\mathbb E\sum_i \sigma_iQ_i(t)
 \ \le\ C T \sum_i d_i r_i.                                      \tag{1}
$$
Here $C$ is a numerical constant. In particular take $\sigma_i=\varepsilon$. The total expected backlog, averaged over **any prefix**, is at most $2CM/\varepsilon$. This upper bound also controls the cost measured relative to a non-anticipatory policy that knows the rates.

For the statistic in the frozen display, we obtain the following sharp worst-case laws. Write $F(G,\varepsilon)$ for that minimax value and maximize it over graphs with the indicated counts, permitting isolated servers. For $K\ge2$, $N\le M\le NK$ and $0<\varepsilon\le c\min\{1,K/N\}$ with a universal $c>0$,
$$
 \max_{G:\, |E|=M} F(G,\varepsilon)
   \ \asymp\ \frac{\min\{M,\ M-N+K,\ K^2\}}{\varepsilon}.        \tag{2}
$$
The constants are independent of all four parameters. Both service conventions give this order. For $K\ge N$ the numerator is just $M$. A dense square network really can cost order $N^2/\varepsilon$. For $K<N$ two refinements matter. Every queue must have one edge even when it receives almost no work. Also only $K$ units of capacity can be offered per slot.

For one server, with independent Bernoulli arrivals and $N\ge2$, the order is instead
$$
 F(G,\varepsilon)\asymp\frac{1-N\varepsilon}{N\varepsilon},
 \qquad 0<\varepsilon\le 1/N.                                  \tag{3}
$$
The rule drawing a uniformly random waiting job works without learning any rates. A potential on pairs of waiting jobs proves the bound.

Equations (1)–(3) distinguish a graph-specific guarantee from a worst case at fixed counts. Two graphs with identical counts can have very different values. We give explicit examples, a tractable upper bound using a weighted flow, and an exact variational characterization for an arbitrary fixed graph and any feasible slack. The latter is a limit of finite games. It does not give a simple closed formula or a polynomial running-time bound for the value of every graph.

### Which cost and which model?

We use the Bernoulli model, service before arrivals and additive per-queue slack of [Freund, Lykouris and Weng, pp. 7–9](https://arxiv.org/pdf/2308.07817v1#page=7). Their Definition 2 and the capacity condition are on p. 8. A physical server in our notation is a worker in their bipartite example. Their schedule coordinates in that example are **edges**. Their Theorem 4 on p. 19 already gives inverse-slack dependence up to logs with larger network factors. The question's display counts the entire backlog. The source's cost subtracts a benchmark. Our lower bounds below concern the display, and we specify when they survive that subtraction. Arrival rates alone without a distributional condition would be insufficient. For instance, attach a queue with one certain server and independent batches of mean below $1/2$ and infinite second moment. The batch of size $a$ in slot $t$ still contributes at least $(a-j+1)_+$ jobs at slot $t+j$ for $j\ge1$. Summing these disjoint contributions from the first half of a prefix for up to half its length gives unbounded expected time averages by monotone convergence. One may add idle dedicated queues.

At slot $t$ the scheduler sees $Q(t)$. Every chosen edge $e=(i,j)$ attempts a distinct job of queue $i$, using server $j$ once. Each server can attempt at most one job in the slot. In the matching version each queue can also attempt at most one. An attempt succeeds with probability $\mu_e\in[0,1]$. Service coins are fresh and independent across edges and times. Write $D_i(t)$ for the number of successes. Independent arrival vectors $A(t)\in\{0,1\}^N$ have a common law of mean $\lambda$ and are independent of service coins. The upper bound (1) allows dependence across arrival coordinates. For (2) and (3) take independent coordinates, as in the question. Thus
$$
 Q_i(t+1)=Q_i(t)-D_i(t)+A_i(t),\qquad Q_i(1)=0.
$$
Randomization of the policy is independent of the environment.

Call a schedule **nominal** if it satisfies the server constraints and any matching constraints, disregarding job availability. Let $P$ be the convex hull of nominal incidence vectors. It has the standard nonnegative column-sum constraints of at most one, plus row-sum constraints of at most one for matchings. The bipartite incidence matrix is totally unimodular. Equivalently one may define $P$ by randomizing among schedules. A rate vector $r$ is feasible if some $x\in P$ has $\sum_j x_{ij}\mu_{ij}\ge r_i$. By thinning we may take equality. Put $s_e=x_e\mu_e$. Throughout the upper bound the comparator $x$ and its **successful service rates** $s$ are fixed and hidden. We take $d_i\ge1$. Positive common slack implies this automatically.

The question about an instance-dependent analogue of Lai–Robbins needs quantifiers. In §8 we give simultaneous inequalities for a single policy, a lower bound for policies constrained to work across alternatives, and an exact description of attainable instance costs. A fixed instance alone does not force exploration. Its infimum over all policies allows a policy tailored to that instance. The supremum over finite prefixes also differs from an asymptotic coefficient multiplying $\log T$.

### Main mechanism

An estimate of how frequently to activate an edge can be expensive when many attempts fail. Instead we keep a potential for $s_e$, the frequency of successes that would be supplied by a feasible static allocation. A successful observation changes the conditional mean of that quantity by an amount related to the shortfall of the current decision. A square-root potential converts this statement into a quadratic bound. A one-slot minimax argument then eliminates the prior. The resulting policy uses a convex program with small second-order cones. We reset its accounting at powers of two and scale each row by the arrivals already observed. This is what gives the factor $d_i r_i$ in (1).

## 2. A decision rule for a single slot

For $0\le s\le1$ and $b>0$ define
$$
 L(s,b)=bs+\frac1{4b}-\sqrt{s}
        =\frac{(2b\sqrt s-1)^2}{4b}.
$$
If the mean of a random $s$ is $m$, the least expected potential over $b\ge1/2$ has infimum $\sqrt m-\mathbb E\sqrt s$. For $m>0$ take $b=1/(2\sqrt m)$. Restricting to $[1/2,B]$ increases this infimum by at most $1/(4B)$ for $B\ge1/2$. Indeed, if the minimizer exceeds $B$, then $0\le 2B\sqrt m<1$ and $L(m,B)\le1/(4B)$, including $m=0$.

**Information from a success.** Take any finite prior on a pair $X,U\in[0,1]$, possibly dependent. Let $S=XU$, $m=\mathbb E S$, $p=\mathbb E X$, $\nu=\mathbb E U$ and $y=p\nu$. Activate independently with probability $p$. Given activation a Bernoulli trial of mean $U$ is observed. With $m_1,m_0$ the two posterior means of $S$ conditional on success and failure, put
$$
 J=p(\sqrt m-\nu\sqrt{m_1}-(1-\nu)\sqrt{m_0}).
$$
Null outcomes get arbitrary means in $[0,1]$. For $m>0$,
$$
 J\ \ge\ \frac{(m-y)_+^2}{8\sqrt m}.                            \tag{4}
$$
In fact $p,\nu$ are positive. By Cauchy–Schwarz,
$m^2\le p\,\mathbb E[XU^2]=y m_1$. The identity
$$
 2\sqrt m\,J
 =p\{\nu(\sqrt{m_1}-\sqrt m)^2+(1-\nu)(\sqrt{m_0}-\sqrt m)^2\}
$$
follows by conditioning. If $m>y$, the success term on the right is at least
$(m-\sqrt{my})^2\ge (m-y)^2/4$. This proves (4). If $m=0$, then $J=0$ and the shortfall is nonpositive.

Use any current $b\in[1/2,B]$. On activation choose the clipped posterior minimizer $b'$ separately for each outcome. Otherwise keep $b$. The expected decrease in $L(S,\cdot)$ is at least $J-p/(4B)$, since replacing the initial estimate by the prior minimizer could only reduce this decrease. Consequently, for a weight $w\ge0$, scale $u>0$, degree $d\ge1$, $a=\sqrt{du}$ and price $\beta>0$,
$$
 w(m-y)+\beta a\,\mathbb E[L(S,b')-L(S,b)]
 \ \le\ \frac{w^2}{\beta}\left(\frac1d+\frac m u\right)
       +\frac{\beta a p}{4B}.                                    \tag{5}
$$
Indeed the maximum of $wz-\beta a z^2/(8\sqrt m)$ is $2w^2\sqrt m/(\beta a)$, and $2\sqrt m/a\le1/d+m/u$. The case $m=0$ follows directly. This argument allows the trial mean and the desired activation to be strongly dependent.

### Eliminating the prior

Fix a subset of active rows, with numbers $w_i\ge0$, $u_i>0$, $a_i=\sqrt{d_i u_i}$ and the same $\beta>0$. Work on the edges of those rows. Delete the other rows from the nominal action polytope. In the lemma below the current $b_e$ lies in $[1/2,B_i]$, with
$$
 B_i\ge\max\left\{\frac12,\frac{\beta a_i d_i}{u_i}\right\}.
$$
For a nominal allocation $x$ on these rows and means $\mu$, again set $s_e=x_e\mu_e$. The controller chooses activation marginals $p\in P$ restricted to the active rows and an update $b'_e$ for each possible outcome on each edge. An unattempted edge keeps its old value. The choice precedes all new observations.

**Slot lemma.** The controller can choose these quantities so that simultaneously for every $x$ and $\mu$,
$$
 \sum_{e=(i,j)}
 \left\{w_i(s_e-p_e\mu_e)+
 \beta a_i\,\mathbb E_{\rm slot}[L(s_e,b'_e)-L(s_e,b_e)]
 -\frac{w_i^2}{\beta}\left(\frac1{d_i}+\frac{s_e}{u_i}\right)\right\}
 \ \le\ \frac14\sum_i u_i .                                      \tag{6}
$$
The expectation here is over the activation and the service outcome at the indicated fixed means. No observations of unused edges are required.

To prove this, first restrict the adversary to finitely many pairs $(x,\mu)$. For any mixture over them, take $p=\mathbb E x$, a feasible activation vector. Sample a schedule with these marginals using randomness independent of the pair. On each activated edge use the update in (5) with $X=x_e$ and $U=\mu_e$. This update uses only that edge's outcome. Summing (5) gives the desired inequality averaged over the mixture. This relies on the common feasibility of the mean activation vector. There is no requirement that edge activations be mutually independent.

Here are the details justifying reversal of quantifiers. Use variables $p_e$ and $c_e^k=p_e b_e^k$, $k=0,1$, where $b_e^k$ is the new value on an activated edge with outcome $k$. Impose $p_e/2\le c_e^k\le B_i p_e$. For fixed $(x,\mu)$ the weighted change for outcome $k$, before multiplying by its conditional probability, is
$$
 (c_e^k-p_e b_e)s_e+\frac{p_e^2}{4c_e^k}-\frac{p_e}{4b_e}.          \tag{7}
$$
The quotient is zero at $(0,0)$. It is convex by the perspective construction and continuous on the indicated wedge. The controller's domain is compact and convex, the payoff convex and continuous there and linear in a mixing distribution. The finite-adversary minimax theorem now gives one decision for the entire finite list. The closed sets of feasible decisions for individual pairs have the finite intersection property. Compactness gives (6) for all pairs. On edges of zero probability one can assign either update to be $b_e$.

This proof uses posterior means to certify a **frequentist** decision rule. At run time one solves (6). No prior over instances or access to the comparator is needed.

## 3. Computing the rule

We spell out a polynomial-size second-order cone formulation, in exact real arithmetic. This also gives small tests of (6) without discretizing service probabilities.

For each outcome replace $p_e^2/(4c_e^k)$ by a variable $v_e^k\ge0$ with $4v_e^k c_e^k\ge p_e^2$. This is a rotated cone. Insert the modified (7) in (6), multiplying by $1-\mu_e$ for $k=0$ and by $\mu_e$ for $k=1$. Increasing $v$ can only make the constraint harder, so feasibility is unchanged.

For fixed $\mu$ the expression is affine in $x$. Thus we can restrict $x$ to nominal schedules. On one edge, for the two cases $x_e=l\in\{0,1\}$, the summand is a quadratic $f_{el}(z)$ in $z=\mu_e\in[0,1]$ with coefficients affine in the decision variables. Introduce upper bounds $h_{el}$ such that
$$
 h_{el}-f_{el}(z)=(1,z)R_{el}(1,z)^\top+\gamma_{el} z(1-z),
 \qquad R_{el}\succeq0,\quad\gamma_{el}\ge0.                      \tag{8}
$$
Equate the three coefficients. Positivity of a two by two symmetric matrix is a rotated cone constraint. For completeness, a nonnegative quadratic on this interval has the form
$A(1-z)^2+2Cz(1-z)+Bz^2$ with $A,B\ge0$ and $C\ge-\sqrt{AB}$. This follows by considering the ratio $z/(1-z)$ including its limits. Subtract the square of $\sqrt A(1-z)-\sqrt Bz$ to get the required nonnegative remainder. This proves exactness.

It remains to enforce
$$
 \sum_e h_{e0}+\max_{x\in P}\sum_e x_e(h_{e1}-h_{e0})
 \le \frac14\sum_i u_i .
$$
Use nonnegative server prices and, for matchings, nonnegative queue prices. On every edge require the sum of its incident prices to dominate $h_{e1}-h_{e0}$. Add the prices to $\sum_e h_{e0}$ in the last inequality. Linear programming duality proves equivalence. For any fixed nominal schedule the means can attain their separate edge maxima, so these steps did not inflate the required right side. Sample the resulting $p$ by a decomposition into nominal schedules. In the assignment version the servers can randomize independently.

All choices can be fixed separately for the finitely many possible histories at each time. The size claim concerns the formulation. We do not assert a bit complexity bound for exact conic feasibility. For an implementation of the decision rule one can allow the right side of (6) to be $\sum_i u_i$ throughout. A dense enumeration of rational mixtures of feasible schedules and rational updates in the intervals then suffices, by continuity and the strict margin when the active set is nonempty. Each candidate can be tested by maximizing quadratics and solving the matching or assignment problem above. With the scales below all data for that test are real algebraic numbers if past updates are rational. The empty problem prescribes no service. The bounds below use this more permissive right side.

### Full policy

Start a new block at $H=1,2,4,\ldots$. Its slots are $H,\ldots,2H-1$. Let $n_i=\sum_{t<H}A_i(t)$. Set
$$
 \beta=128H,\qquad u_i=n_i/H,\qquad a_i=\sqrt{d_i u_i}.
$$
Rows with $n_i=0$ sit out the block. For each other row initialize
$$
 b_e=\frac12\sqrt{d_i/u_i},\qquad B_i=\frac{\beta a_i d_i}{u_i}.
$$
Since $0<u_i\le1$, these parameters obey the slot lemma. Each slot, use just the rows with $n_i>0$ and $Q_i(t)\ge d_i$ as the active set. Set $w_i=Q_i(t)$ and implement (6) with the relaxed right side. No decision so obtained tries to serve more jobs than are available. Keep the values of unattempted edges, including all inactive ones. The only reset is of the controller's internal numbers. The physical queues continue uninterrupted.

Sitting out small queues simplifies the proof and can waste service. In particular the policy can leave a few jobs waiting forever on a row with no further arrivals. The performance criterion is a bound on queue lengths. If desired, any feasible extra service on inactive rows can be added after sampling the active schedule, ignoring its outcome for the potential update. Every inequality below still holds. One may, for example, devote unused workers to small queues. We make no per-job delay guarantee.

## 4. Controlling all prefixes

The empirical scale $u_i$ can be much smaller than the true arrival rate. We give details to handle this without a logarithmic price.

**Arrival lemma.** Fix a row, write $Q=Q_i(t)$ for any slot in the block, $X=n_i$, $z=H\lambda_i$, $\sigma=\sigma_i$, $r=\lambda_i+\sigma$. Ratios with $X=0$ below are read as zero. Then
$$
 \begin{aligned}
 \mathbb E[Q\,{\bf1}_{X=0}]&\le 2,\\
 \mathbb E[Q^2 r/u_i\,{\bf1}_{X>0}]&
 \le 4\mathbb E Q^2+9H\sigma\mathbb E Q+1200H r .               \tag{9}
 \end{aligned}
$$
Let $Y$ count all arrivals to the row in the block, including future slots. Then $Q\le X+Y$, $Y$ is independent of $X$, $\mathbb EY=z$ and $\operatorname{Var}(Y)\le z$. The claims are immediate if $z=0$, or for the second inequality if $H=1$. For $H\ge2$, $X$ is binomial with mean at least $z/2$. Hence $\mathbb E[Q{\bf1}_{X=0}]\le z\exp(-z/2)\le2$, with the first bound in (9) also true at $H=1$.

On $0<X<z/4$, the bound
$$
 \Pr\{X<z/4\}\le e^{z/4}\mathbb E e^{-X}
 \le \exp\{z/4-(1-e^{-1})z/2\}\le e^{-z/16}
$$
and $Q^2/X\le2X+2Y^2$ give an expected contribution to $Q^2/X$ at most $(3z+2z^2)e^{-z/16}\le1072$. In the last inequality use $v^k e^{-v}\le k!$ for $v=z/16$ and $k=1,2$.

On $X\ge z/4$ we have $Q^2 z/X\le4Q^2$. To handle $Q^2 H\sigma/X$, use $Q^2/X\le9Q$ if $Y\le8X$. Otherwise $Y>2z$, so
$$
 Q^2/X\le (9/8)^2Y^2/X \le 24(Y-z)^2/z.
$$
The last expression has expectation at most $24$. Combining the bounds proves (9).

**Proof of (1).** Define
$$
 V_t=\mathbb E\sum_i Q_i(t)^2,\quad W_t=\mathbb E\sum_i\sigma_i Q_i(t),
 \quad D=\sum_i d_i r_i,\quad
 R_t=\mathbb E\sum_i Q_i(t)(r_i-D_i(t)).
$$
Here $D$ is a deterministic sum and $D_i(t)$ a departure count. With $0\le D_i(t)\le d_i$,
$(A_i(t)-D_i(t))^2\le A_i(t)+d_i D_i(t)$. The total departures on every prefix are bounded by total arrivals in that row. Expanding squares, using fresh arrivals and summing gives
$$
 V_{T+1}+2\sum_{t\le T}W_t \le 2DT+2\sum_{t\le T}R_t .            \tag{10}
$$
This charge for actual departures avoids a per-slot cost proportional to a squared maximum schedule size.

Let $I$ be any nonempty prefix of a block of length $H$. On rows with $X=0$, the first inequality of (9) bounds the expected shortfall by $2r_i$ per slot. On other inactive rows it is at most $d_i r_i$. Restrict the comparator to active rows by dropping the remaining edges. Conditional on the past, (6) applies since the comparator is feasible after this deletion. On active rows the sum of the last charges inside (6) is
$$
 \frac1\beta\sum_{i\ {\rm active}}Q_i(t)^2(1+r_i/u_i).
$$
Sum the potential differences with the fixed hidden $s_e$ over $I$. Every inactive edge in a row with $n_i>0$ keeps its value, so the terms telescope even if the active set changes. The terminal potentials are nonnegative. For each initialized row the initial sum satisfies
$$
 a_i\sum_{j}L(s_{ij},b_{ij})\le d_i(r_i+u_i)/2.
$$
Its expectation, counting uninitialized rows as zero, is at most $d_i r_i$. Also $\sum_i\mathbb E u_i\le D$. Hence (9), (6) with the relaxed right side, and $\beta=128H$ imply
$$
 \sum_{t\in I} R_t
 \le 128HD + \sum_{t\in I}
 \left(14D+\frac{5V_t}{128H}+\frac{9W_t}{128}\right).          \tag{11}
$$
Indeed the constant inside the sum can be taken as $3+1+1200/128<14$.

The starting powers of two used by time $T$ sum to less than $2T$. Write $H(t)$ for the current power of two. Equations (10) and (11) imply
$$
 V_{T+1}+\sum_{t\le T}W_t
 \le 542DT+\frac{10}{128}\sum_{t\le T} V_t/H(t).               \tag{12}
$$
Starting at $V_1=0$, induct on $T$. Given $V_t\le 1024D(t-1)$ for $t\le T$, each ratio is at most $2048D$. Thus the right side is at most $702DT$, proving (1) with $C=1024$. There was no union bound over times.

### Graph-specific implications

For a fixed instance, take any feasible margin vector. The same controller obeys all the resulting inequalities. In particular one may plug in the **largest** feasible common margin in $(0,1]$ even when the controller does not know it. With $\sigma_i=\varepsilon$, the cost is at most $1024\sum_i d_i(\lambda_i+\varepsilon)/\varepsilon$. For an upper bound depending only on $G$ maximize $\sum d_i r_i$ over fractional flows on the edges with server capacities one and row totals in $[\varepsilon,b]$, where $b=1$ for matchings and $b=1+\varepsilon$ for assignments. The hidden $s$ itself is feasible. This weighted flow bound can be considerably below $M$.

Since $\sum r_i\le K$, $r_i\le2$ and $d_i\le K$, we have $D\le2M$, $D\le K+2(M-N)$ and $D\le K^2$. This proves the upper side of (2). It holds over the full feasible range $0<\varepsilon\le1$. For a graph with no feasible instance we make no minimax claim. The small constant in (2) is needed only in the lower-bound statement. For example at $N\varepsilon=K$ every feasible arrival vector must vanish.

## 5. Dense graphs that are hard to learn

This section proves the lower bound for complete blocks. We keep numerical constants small for transparency of the probability estimates, without trying to optimize them. Take $2\le n\le k$ active queues and servers respectively, and suppose all $nk$ edges are available. We will use only a subset in some cases, setting the other service probabilities to zero. After generating the ordinary feedback with fresh coins, one may generate additional observations by the same causal kernel in all compared environments, conditional on the past, the action **and the current ordinary feedback**. This includes independent components with fixed laws and padded edges of known rate zero. Conditioning only on the past and action would be insufficient. For example, revealing the uniform draw used to generate a Bernoulli success can distinguish two nearby means with certainty on an interval of draws, even though the draw alone has the same distribution in both models.

**Block lemma.** For either convention and $0<\varepsilon\le 2^{-24}$, on some feasible instance in the block the expected total backlog averaged over a suitable prefix is at least $c_0 nk/\varepsilon$, for an absolute $c_0>0$. This holds even when the arrival rates are revealed. In proving the lemma for a block alone, any inactive queues below will have zero arrivals and access to reserved capacity for their slack. We give the precise small-size conventions at the end of this section.

### The experiment

Put $g=64\varepsilon$. Consider a group of $h$ edges with one uniformly random preferred edge. At most one is attempted per slot. Its success probability is $(1/2+g)/L$ instead of $1/(2L)$, where $L\ge1$. Hold other groups fixed. Compare with the null experiment having no preferred edge in this group. If $N_j(t)$ counts attempts on edge $j$ up to and including slot $t$, the relative entropy of the history under the null versus preference $j$ is at most
$$
 8g^2\,\mathbb E_0 N_j(t)/L .
$$
Indeed the one-observation Bernoulli divergence is bounded by the squared difference divided by the alternative variance, which is at least $1/(8L)$. Use the chain rule with identical action kernels at each history. Given the ordinary observations, the added kernel contributes zero relative entropy. Thus by Pinsker's inequality and concavity of the square root,
$$
 \frac1h\sum_j\mathbb E_j N_j(t)
 \le t\left(\frac1h+2g\sqrt{\frac{t}{Lh}}\right).               \tag{13}
$$
The null need not be feasible. The policy can be extended arbitrarily on any histories it leaves undefined. This change of measure is the usual hidden-best-arm argument, used also in the single-queue lower bound of [Freund, Lykouris and Weng, Appendix C, p. 41](https://arxiv.org/pdf/2308.07817v1#page=41).

Choose $T_0=\lfloor 2^{-24}Lh/g^2\rfloor$ with $h,L$ as specified in each case. Since $g\le2^{-18}$, $T_0\ge 2^{-25}Lh/g^2\ge2$. For every $t\le T_0$, the second term in parentheses in (13) is at most $1/2048$. Draw preferences independently in different groups and apply (13) to one group at a time before imposing a feasibility event. The average **number** of preferred attempts over any event of probability $p_0>0$ is at most its unconditional expectation divided by $p_0$. This last step uses nonnegativity and is only used with the probabilities verified below.

### Matchings with many queues

First let $n\ge1024$. Reserve $b=\lfloor n/2\rfloor$ known fast servers that give probability $1/2+g$ on every incident edge. The other $h=k-b$ servers have baseline probability $1/2$. Each row has one independent uniform preference among these $h$ servers, as above with $L=1$. All rows have arrival rate
$$
 \lambda_i=1/2+\alpha g-\varepsilon,\qquad \alpha=9/16 .
$$
Let $Z$ be the number of distinct preferred servers. Then
$\mathbb E Z=h(1-(1-1/h)^n)\ge nh/(n+h)\ge n/3$.
Thus $Z\ge n/4$ with probability at least $1/9$, since $Z\le n$.

On this event choose a distinct representative row for every occupied preferred server. Give each representative mass $\alpha$ on that preferred edge and each other row mass $\alpha$ on known fast servers. This is possible since $\alpha(n-Z)\le27n/64\le b$. Complete to row totals one using residual column capacities on the complete graph. Total residual capacity suffices since $k\ge n$. The resulting fractional matching offers at least $\lambda_i+\varepsilon$ to every row.

Conditional on the event, the expected number of preferred attempts through $t$ is at most $9nt(1/h+1/2048)\le nt/32$. Known fast attempts contribute at most $bt$. Relative to a baseline of $nt/2$ expected departures, the total extra service is at most $gnt(1/2+1/32)$. The arrivals exceed this upper bound on total departures, including the baseline, by at least $\varepsilon nt$. Thus
$$
 \mathbb E\left[\sum_i Q_i(t+1)\ \middle|\ Z\ge n/4\right]
 \ge \varepsilon n t,\quad t\le T_0.                             \tag{14}
$$
The conditional expectation averages over instances, observations and any internal randomness. Summing (14) over $0\le t<T_0$ proves the claim for one fixed feasible instance since $h\ge k/2$.

### Several servers may work on one queue

Let again $n\ge1024$. Use $L=\lfloor k/n\rfloor$, $k'=Ln\ge k/2$, with the remaining servers of rate zero. Set $b=\lfloor k'/2\rfloor$ known fast servers of rate $(1/2+g)/L$. The other $\ell=k'-b$ servers have baseline $1/(2L)$. Each of these **servers** has one independent uniform preferred queue. Now $h=n$. The per-row arrival rate and $\alpha$ are as in the matching construction.

Let $C_i$ count preferences for row $i$ and $Z=\sum_i\min\{C_i,L/2\}$. To lower bound its expectation, count each of the $\ell$ preferences with weight $1/2$ if at most $L-1$ others favor the same row. Each such test passes with probability at least $1-(\ell-1)/(nL)\ge1/2$ by Markov's inequality. Hence $\mathbb E Z\ge\ell/4\ge k'/8$. Since $Z\le k'/2$, the event $Z\ge k'/12$ has probability at least $1/10$.

On this event allocate the indicated mass $Z$ to preferred edges. No row gets more than $L/2$ so far. Bring every row to $\alpha L$ fast mass using the known servers. This works since $\alpha k'-Z\le (9/16-1/12)k'\le b$. Fill row totals to $L$ using the remaining capacities. This is a feasible nominal assignment and offers the required rate. Conditional on the event, (13) bounds expected preferred attempts by $10\ell t(1/n+1/2048)\le k't/32$. Known fast attempts number at most $k't/2$. The resulting departure bound is again $nt/2+gnt(1/2+1/32)$, proving (14) with the new event. Here $Lh=k'$, so the same conclusion holds.

### Small blocks and the benchmark

Here and below we use a dedicated queue with arrival probability $1/2-\varepsilon$ and service probability $1/2$ as a basic example. Attempting whenever possible pathwise minimizes its backlog under common service coins. More generally for arrival probability $\lambda<\mu$ and service probability $\mu$, its limiting mean is $\lambda(1-\lambda)/(\mu-\lambda)$. For example the birth and death probabilities above zero are $\lambda(1-\mu)$ and $(1-\lambda)\mu$, and the upward probability from zero is $\lambda$. Summing the resulting geometric tail gives the formula. Starting empty gives the same limit of expected values by monotone coupling with the stationary chain, which has finite second moment. In this use $0<\lambda<\mu<1$. Thus for $k<4096$ take $n$ dedicated queues to prove the block lemma with a smaller universal constant.

Suppose $2\le n<1024$ and $k\ge4096$. For matchings, give $n-1$ rows one dedicated server each with rate one and no arrivals. In the remaining row use $h=k-n+1$ servers, $L=1$ and one preference. Give it arrival rate $1/2+g-\varepsilon$. Using the known preferred server would supply the required slack. Equation (13) shows that the expected excess of arrivals over departures by slot $t\le T_0$ is at least $\varepsilon t$. As $n$ is bounded, this proves the stated order.

For assignments, retain two active rows and reserve one server for each other row as just described. Use the largest even $k'=2L\le k-n+2$ among the remaining servers. Every one of these $k'$ servers independently prefers one of the two active queues, with probabilities $1/2,1/2$. There is no known fast pool. Use the probabilities in (13), now with $h=2$. With probability at least $1-16/k'$ both counts lie in $[3k'/8,5k'/8]$ by Chebyshev's inequality. Conditional on this event one can give each row $3L/4$ preferred mass, completing its total to $L$. Take arrival rates $1/2+3g/4-\varepsilon$. The expected fraction of preferred attempts relative to $k't$ is at most $(1/2+1/2048)/(1-16/k')<0.52$ through every $t\le T_0$. This again yields at least $\varepsilon t$ excess arrivals per active row on average. Since $k'\ge k/2$ and $n$ is bounded this finishes the block lemma.

The lower bounds using dedicated queues count congestion even with known service rates. In contrast, in the large dense constructions the benchmark cost can be separated. Use the displayed feasible fractional allocation with its row totals $L$ (one in the matching case). It decomposes into schedules of exactly $L$ attempts per active row by bipartite integrality with these integral margins. Thin the service opportunities if necessary to achieve the target means. Draw schedules independently across slots. In the constructions, on every such schedule the sum of service probabilities in a row is at most $1/2+g$. Consequently its offered success count has bounded second moment by independence. Attempt all offered jobs whenever $Q_i\ge L$ and idle that row otherwise. For $Z_i=(Q_i-L)_+$, the conditional drift of $Z_i^2$ is bounded by $C_1-2\varepsilon Z_i$. Above the boundary this follows by expanding the square and using the second moment. At or below it, the next excess is at most one. Thus the comparison policy has prefix-average total at most $C_2 n(L+1/\varepsilon)$ on those active rows. In particular on dense square blocks with $n=k$ tending to infinity the order $n^2/\varepsilon$ survives subtraction of this or a better benchmark.

## 6. From blocks to all counts

Put $B=\min\{N,K\}$ and $m=M-N$. The numerator in (2) is $\min\{B+m,K^2\}$. We may fill out an edge count by adding arbitrary missing edges with service probability zero. These consume no capacity in the comparator, and a learner can even be told which they are. The lower bounds apply to attempts on the useful edges under any scheduling rule.

First use $q=\lfloor B/2\rfloor\ge B/3$ dedicated queues and servers. Assign every remaining queue to a single remaining server, spreading them as evenly as possible. Give these filler queues no arrivals and service rate one. Each such server has at most $\lceil 2N/K\rceil$ filler rows, so even after reserving $\varepsilon$ for each there is enough capacity for $\varepsilon\le2^{-24}\min(1,K/N)$. This uses $N$ edges before filling. It gives $\Omega(B/\varepsilon)$.

If $K<4$ or $m<4$ this already suffices up to a constant. Otherwise choose
$$
 k=\min\{\lfloor K/2\rfloor,\lfloor m/2\rfloor\},
 \qquad n=\min\{N,k,\lfloor m/k\rfloor\}.
$$
These satisfy $2\le n\le k$. Use a complete block and attach every remaining row to one of the remaining servers as before. The total $nk+N-n$ does not exceed $M$. The block has $nk\ge c_3\min\{m,K^2\}$ for a numerical $c_3>0$. Indeed if $m<K$, then $k\ge m/3$ and $n\ge2$. If $m\ge K$, then $k\ge K/3$, $Nk\ge m/3$ since $m\le NK$, and $k\lfloor m/k\rfloor\ge m/2$. Take the minimum with $k^2\ge K^2/9$. Apply the block lemma. Taking the larger of the two graph lower bounds proves (2).

## 7. One server and a topology separation

Here every queue has its only edge to the same server. Write $\mu_i>0$ for its success probability at queue $i$. Feasibility is
$$
 \rho:=\sum_i\lambda_i/\mu_i \le 1-\varepsilon\sum_i1/\mu_i
 \le 1-N\varepsilon .
$$
Serve a uniformly random waiting job each slot if one exists. This is discrete-time processor sharing by random selection. We prove a bound uniform in the service heterogeneity. Omit zero-arrival classes in the analysis below. If none remain the cost is zero.

Set $w_i=\lambda_i/\mu_i$ on the remaining classes and define the positive linear operator
$$
 (Ba)_i=\sum_j\lambda_j\frac{a_i+a_j}{\mu_i+\mu_j}.
$$
In the weighted sum norm $\|a\|=\sum_i w_i|a_i|$, the operator norm is at most $\rho$. Indeed for nonnegative $a$, exchange the two indices in the term involving $a_j$ to obtain
$\sum_i w_i(Ba)_i=\rho\sum_i w_i a_i$. Thus $a=(I-B)^{-1}{\bf1}$ exists, is positive and satisfies
$$
 \sum_i w_i a_i=\rho/(1-\rho).
$$
Use a potential with a summand $a_i/\mu_i$ for each individual waiting job of class $i$ and a summand $(a_i+a_j)/(\mu_i+\mu_j)$ for each unordered pair of distinct jobs of classes $i,j$, allowing $i=j$.

Consider $q>0$ jobs. The expected potential removed by service from the individual terms is $\sum_i Q_i a_i/q$. For a pair the two ways of completing one member remove its term in expectation by $(a_i+a_j)/q$. Summing gives an additional $(q-1)\sum_i Q_i a_i/q$. Thus expected removal is $\sum_i Q_i a_i$, also true when empty. Interactions between new and surviving jobs add at most $\sum_i Q_i(Ba)_i$ in expectation. New individual terms add $\sum_i w_i a_i$. New pairs add
$$
 \sum_{i<j}\lambda_i\lambda_j\frac{a_i+a_j}{\mu_i+\mu_j}
 \le\sum_i\lambda_i a_i\sum_j\lambda_j/\mu_j
 \le\rho\sum_i w_i a_i ,
$$
using independence across queues here. The expected drift is at most $-q+(1+\rho)\rho/(1-\rho)$. Telescoping proves the upper bound in (3).

For the lower bound let every service succeed, put $r=1-N\varepsilon$, and take independent arrivals of rates $r/N$. Work conservation minimizes the total pathwise. Its total queue $q$ evolves by $q'=(q-1)_++A$ with $A$ the total number of arrivals. For $0<r<1$ this process has a stationary law with finite second moment. Indeed a small positive $v$ gives $\mathbb E e^{v(A-1)}<1$ by the derivative at zero, yielding a geometric drift for $e^{vq}$ outside zero. Equivalently the reversed partial sums of $A-1$ have a supremum with exponential tail by a union bound. The empty-start mean converges to the stationary mean by the recursion and this tail bound. In stationarity $\Pr(q>0)=r$, and expanding the square gives
$$
 \mathbb E q=r+\frac{\mathbb E[A(A-1)]}{2(1-r)}
 =r+\frac{r^2(1-1/N)}{2(1-r)}\ge\frac{r}{4(1-r)} .
$$
This also gives the lower bound on the supremum of the prefix averages. At $r=0$ every feasible instance has zero arrivals.

As an illustration, take $N=2m$, $K=2$, $M=2m$, $m\ge2$, and $0<\varepsilon\le1/(8m)$. In one graph each server has $m$ private queues, in the other they have $1$ and $2m-1$. Each queue has degree one in both graphs. The first graph has cost of order $1/(m\varepsilon)$, by (3) applied separately and the simultaneous stationary lower bounds. In the second the dedicated single queue can already force order $1/\varepsilon$ and the upper bound has the same order by (1) and $D\le2$. This factor $m$ rules out a two-sided formula depending only on the three counts for each individual graph.

## 8. Instance costs and alternative service laws

For this section write $\theta=(\lambda,\mu)$, with independent arrivals, and $B_\theta(\pi)$ for the supremum in the question for a given learning policy. One can ask for the entire vector of these costs over a class $\Theta$. This forms a simultaneous decision problem. For example one may single out a target instance while imposing a common cost bound on all the others. Equation (1) supplies one attainable envelope. This section gives a necessary information condition. Sections 9–10 give both a characterization and a converging finite-horizon approximation.

The distinction from a requirement of logarithmic identification is substantive. If the class has a common static schedule with positive margin, exploration can be unnecessary even if the best service edges differ. For instance give each of two queues two private servers, allow one attempt per queue and let arrivals have rate $1/4$. In each row give one server rate $1/2$ and the other $3/4$ in either order. Serving always on the first edge keeps the queue means bounded by $3/4$ per row, by the dedicated-queue formula and monotonicity. There need be no samples at all from the second edge. A prescribed tight cost target can impose different requirements.

For $v\ge0$ with $\sum_i v_i=1$ define the deficit of a nominal allocation $x\in P$ by
$$
 d_\theta(v,x)=\sum_i v_i\left(\lambda_i-\sum_j x_{ij}\mu_{ij}\right).
$$
Fix $T\ge4$, a cost envelope $b_\theta\ge B_\theta(\pi)$ and positive numbers $\delta_\theta<1/2$. Put
$$
 c_\theta(v)=\frac{6}{\delta_\theta T}
 \left( b_\theta+\sqrt{2T\sum_i v_i^2\lambda_i}\right).
$$
If for some $v,w$ no $x\in P$ satisfies both
$d_\theta(v,x)\le c_\theta(v)$ and $d_\phi(w,x)\le c_\phi(w)$,
then the expected attempt counts $m_e=\mathbb E_\theta N_e(T)$ must obey
$$
 T\sum_i {\rm kl}(\lambda_i^\theta,\lambda_i^\phi)
 +\sum_e m_e\,{\rm kl}(\mu_e^\theta,\mu_e^\phi)
 \ge {\rm kl}(1-\delta_\theta,\delta_\phi).                       \tag{15}
$$
Here $\mathrm{kl}$ is binary relative entropy with the usual endpoint limits and zero counts cost zero. The same count vector must satisfy all these tests against alternatives, $m/T\in P$ and $\sum_j\mu_{ij}^\theta m_{ij}\le T\lambda_i^\theta$. In particular one can test a proposed envelope with linear inequalities in the counts, using a separate vector for each base instance. The condition is necessary and can be weak.

To see (15), reveal an independent uniform time $\tau$ among $\lceil T/2\rceil,\ldots,T-1$. Let $x=N(\tau)/\tau$, using the vector of edge counts. Under $\theta$ the difference between $v^\top Q(\tau+1)$ and $\tau d_\theta(v,x)$ is a centered martingale sum. Condition on the past and the current schedule before observing that slot's coins. The sum of expected conditional variances through any fixed time up to $T$ is at most $2T\sum_i v_i^2\lambda_i$ by independence and the arrival bound on expected departures. This holds at the independent random time as well. The expected queue term at that time is at most $3b_\theta$ because $\lfloor T/2\rfloor\ge T/3$. Apply Markov's inequality to the sum of the queue term and the absolute martingale difference, using $\tau\ge T/2$. This gives $\Pr_\theta(d_\theta(v,x)\le c_\theta(v))\ge1-\delta_\theta$. The analogous statement holds under $\phi$. Disjointness makes the first event have probability at most $\delta_\phi$ under $\phi$. Apply data processing and the history chain rule through $T$, including the independent time. This gives (15).

## 9. A uniform bound on the cost of returning to an empty system

We next show how to use finite games to evaluate an arbitrary graph. It is important to return to zero **after service and before the next arrivals**. If an arrival rate equals one, the state at the beginning of a slot may never be empty.

**Reset lemma.** Fix a positive common slack $\varepsilon\le1$. From any starting backlog $q$, an auxiliary policy needs no knowledge of $(\lambda,\mu)$ and reaches a zero post-service backlog almost surely. The expectation of the sum of the pre-service queue lengths through that slot is at most
$$
 C_* (1+\|q\|_1^2),                                               \tag{16}
$$
where $C_*$ is computable from the graph and $\varepsilon$. The decision to terminate ignores that slot's arrivals. The policy for (1) does not use this auxiliary policy.

**Return to a bounded region.** Take an integer $h\ge (8KM/\varepsilon)^2$, $b\ge16Mh/\varepsilon$. At the start of a length-$b$ block call rows with $q_i\ge Kb$ large. Sample each edge of each large row $h$ times in succession, one edge per slot. Pad to $Mh$ slots with idling. Then use a schedule on the large rows maximizing $\sum_{ij}q_i x_{ij}\widehat\mu_{ij}$ for the rest of the block with these fixed weights and estimates. The large rows cannot run out of jobs for these attempts. The expected maximum absolute estimation error on sampled edges is bounded by the sum of expected errors, at most $M/(2\sqrt h)$. The loss in true weighted service per exploitation slot against the restricted comparator is at most twice that error maximum times $K\sum_{\rm large}q_i$. In expectation this is at most $(\varepsilon/8)\sum_{\rm large}q_i$. The sampling fraction costs at most another $(\varepsilon/8)\sum_{\rm large}q_i$ per slot on average relative to the comparator offering $\lambda_i+\varepsilon\le2$.

Writing $W=\|q\|_1$, this gives
$$
 \mathbb E[\|Q_{\rm next}\|_2^2-\|q\|_2^2\mid q]
 \le -\varepsilon bW +4NK^2 b^2 .
$$
Indeed the large rows have expected service margin at least $\varepsilon/2$ in the weighted sum. Other rows have initial sum below $NKb$, and each coordinate changes by at most $Kb$. Take $R=\lceil 8NK^2 b/\varepsilon+Nb\rceil$. When $W>R$ the drift is at most $-\varepsilon b W/2$, while the cost inside the block is at most $b(W+Nb)\le2bW$. Repeating these blocks until $W\le R$ at a boundary costs at most $4\|q\|_2^2/\varepsilon$ in expectation, by summing to a bounded number of stopped blocks and using monotone convergence. Each such block starts nonempty, so termination is almost sure.

**Draining attempt.** From $W\le R$, try up to $L=N(R+1)$ slots of independent uniformly random nominal schedules, erasing excess attempts in each row to match job availability. Stop at the first post-service zero in this phase. We give a uniform positive lower bound on the probability of success. For the analysis call rows with $\lambda_i>1-\varepsilon/2$ heavy. Delete edges of rate below $\delta=\varepsilon/(4K)$ from the hidden comparator. In the retained graph every heavy row has more than one unit of fractional activation, and every other row has positive activation. This follows because deleting the edges costs at most $\varepsilon/4$ service per row. In the matching version there are no heavy rows.

For any target row there is a nominal schedule covering every heavy row once and the target once in addition. To see this, give a heavy target a second copy. In any nonempty subset of heavy rows the number of neighboring servers exceeds its cardinality by at least one by the fractional activation bound. This suffices even with the extra copy. A light target alone has a neighbor, and adding it to a nonempty set of heavy rows also satisfies Hall's condition. The schedules use only retained edges. For matchings a single edge to the light target suffices.

In succession target each row for $R+1$ slots. With positive probability the random choices realize these schedules, all attempts succeed, and no light row has an arrival. Heavy queues with one successful opportunity per slot cannot increase above the larger of one and the initial count. During their own turn they have two opportunities, so after it they have at most one job before service. Light queues drain during their turns. At the last service all residual counts are zero, unless the attempt already succeeded. A lower bound for this event is
$$
 p_*=\left(\frac{\delta^K(\varepsilon/2)^N}{|\mathcal A|}\right)^L,
$$
where $\mathcal A$ is the finite set of nominal schedules including the empty one. This uses independent arrivals. One may pre-draw the whole successful event, including arrivals that are never inspected by the stopping test.

After a failed attempt the count is at most $R+NL$. Return to the bounded region as above and repeat. The number of attempts is dominated by a geometric variable with parameter $p_*$. Thus (16) holds, for example, with
$$
 C_*=\frac4\varepsilon+
 \frac{L(R+NL)+4(R+NL)^2/\varepsilon}{p_*}.
$$
This bound is very large. Only the uniform approximation argument uses this bound.

## 10. Computing the graph value and simultaneous cost profiles

Let $\Theta$ be any nonempty collection of the independent Bernoulli instances on a given graph with common slack at least $\varepsilon>0$. For horizon $H$ form a game with all deterministic history trees through $H$ as the policy's pure choices. The opposing pure choices are $(\theta,t)$ with $\theta\in\Theta$ and $1\le t\le H$. The payoff is the expected prefix-average backlog. Denote the minimum over policy mixtures of the supremum payoff by $v_H$. These mixtures suffice because the random choices in a finite tree can be drawn at the start. The instance set can be infinite. For the full feasible class it is compact semialgebraic, using the fractional allocation definition, and all the finite-tree payoffs are polynomials in the rates. Thus the value can be evaluated in principle by real quantifier elimination for algebraic input. For a finite class it is an ordinary matrix game.

A family of finite nonnegative budgets $(b_\theta)_{\theta\in\Theta}$ is attainable by a single policy if and only if at every horizon every finite list of instance and time constraints is feasible for one mixture on the corresponding trees. Necessity follows by truncation. For sufficiency use the product, over the countable set of discrete histories, of the compact sets of randomized actions. Every prefix constraint is closed there and depends on only finitely many coordinates. Finite mixtures of trees have equivalent behavioral policies by conditioning their random seed on consistency with the past actions in the history. The likelihood of the observations given those actions is common to the consistent seeds, so this conditioning is independent of the unknown instance. The finite intersection property proves sufficiency. In particular the minimax value $v$ on $\Theta$ is $\lim_H v_H$. With the entire feasible class this is $F(G,\varepsilon)$.

### An effective upper certificate

A limit of lower bounds alone gives no stopping rule for approximation. We give one using (16). The sizes are intended for a computability result. In particular the proof gives no practically small horizon.

Suppose a horizon-$H$ tree mixture has every prefix cost at most $b$ on one instance. We construct one extension, independent of the instance and $b$, using the graph and the common floor $\varepsilon$. Take $H=2^{6j}$ for an integer $j\ge1$. At the start of each cycle draw a fresh tree, an independent uniform cutoff $U\in\{H/2,\ldots,H\}$, and a guard level $B$ uniformly among
$$
 B_l=2^{4j+l},\qquad 0\le l<j .
$$
Write $B_{\min}=2^{4j}$, $B_{\max}=2^{5j-1}$. Execute the tree up through the first slot at which the pre-service total is at least $B$, or through $U$, whichever comes first. At the next slot start the reset policy. When it ends, use its final slot as the empty first slot of a new tree. In detail, the new tree's first queue and first action are empty. Give it the fresh arrivals from the final reset slot. Its second slot coincides with the **next** physical slot. The initial cycle starts at the actual empty state. Each reset terminates before looking at its last arrivals, so the new tree sees the correct law. The last occupied reset slot is charged only to the reset.

Fix an arbitrary physical prefix of length $T$. At every cycle start in this prefix, let $R$ be its remaining length, including the shared slot if present, and count a **planned** length $p=\min(R,U)$. For the estimates we can draw a counterfactual trajectory of the fresh tree through $\min(R,H)$, following it until the cutoff or guard. Let $P$ be the expected sum of the planned lengths over cycle starts. Conditional on a start and $U$, the expected area $A$ under the counterfactual queue through $p$ is at most $bp$. The executed tree cost is bounded by this same area pathwise, since costs are nonnegative. At a shared slot the virtual cost is zero. There are at most $T$ starts, as every cycle advances time.

If $Z$ is the maximum pre-service total on the planned path, then $Z^2\le2NA$. This follows by summing the lower bounds $(Z-hN)_+$ backwards from the maximum, since the path starts empty and increases by at most $N$ per slot. In particular the guard fires by $p$ with conditional probability at most $2Nbp/B_{\min}^2$ given the start and $U$. When it fires, the total at the first reset slot is at most $B+2N$. By (16) the conditional expected cost of the entire reset is at most $C'(1+B^2)$, where we may take $C'=10(1+N)^2 C_*$. The bound holds conditioning only on information through the trigger, before any future trajectory is used. Average the resulting charge over the independent guard. On any fixed counterfactual path,
$$
 \frac1j\sum_{l:B_l\le Z}(1+B_l^2)\le \frac{3Z^2}{j}
$$
by the geometric sum. Thus the expected charge for guarded stops per start is at most $6C'Nb\,\mathbb E[p\mid{\rm start}]/j$.

For an ordinary cutoff $U\le R$ with no guard, (16) instead charges at most $C'(1+Z_U^2)$, where $Z_U$ is the total at slot $U$. Here $Z_U<B_{\max}$, so $Z_U^2\le B_{\max} Z_U$. Averaging over the uniform cutoff, ignoring the guard after this inequality, bounds the expected charge by
$$
 \frac{2C'}H (1+B_{\max}b)\min(R,H)
 \le\frac{4C'}H(1+B_{\max}b)\,\mathbb E[p\mid{\rm start}].
$$
These two bounds also cover a reset cut short by the physical prefix.

On each sample path, planned lengths exceed executed tree lengths only through guards, by at most $H$ per guard. Executed tree intervals lie in the physical prefix and are disjoint because there is at least one reset slot before the next tree starts. In particular a shared first slot overlaps a reset and never an earlier tree slot. Consequently
$$
 P\le T+ 2NH b P/B_{\min}^2 .
$$
Combining these estimates shows that the extension has cost on this instance at most
$$
 \frac{b+6C'Nb/j+4C'(1+B_{\max}b)/H}
      {1-2NH b/B_{\min}^2},                                    \tag{17}
$$
whenever the denominator is positive. The argument applies separately to every instance for the **same** extension. In particular put $b=v_H$ using a minimax finite tree mixture. Then $v_H\le v\le$ (17). By (1), $v_H\le 2048M/\varepsilon$. Both $H/B_{\min}^2$ and $B_{\max}/H$ tend to zero, and $j\to\infty$. This proves an explicit converging bracket for any graph and permits analogous certification of bounded simultaneous instance budgets. It also explains why controlling all prefixes, including short ones, matters in extending finite computations.

## 11. Scope and credit

The original queue-learning papers ask different questions. [Krishnasamy et al.](https://arxiv.org/pdf/1604.06377v1#page=5) study regret against a matching benchmark, and [Bae and Lee](https://arxiv.org/pdf/2606.09668v1#page=1) study the difference in queue lengths at a horizon with contextual service. [Freund, Lykouris and Weng, equations (4)–(7)](https://arxiv.org/pdf/2308.07817v1#page=9) introduce the transient benchmark comparison. Their Lemmas 5.1–5.3 use Lyapunov bounds and a slack-adjusted regret. [Huang, Golubchik and Huang](https://arxiv.org/abs/2303.01745) already combine queue-weighted adversarial bandit learning and Lyapunov drift. We use the stochastic single-hop setting. We have no claim for general routing, contextual uncertainty, or adversarial service.

Information-ratio methods and their conversion to decision rules by minimax are established techniques. See [Russo and Van Roy](https://arxiv.org/abs/1403.5556), [Bubeck and Sellke](https://proceedings.mlr.press/v117/bubeck20a.html) for coordinate information and scale-sensitive bounds, and [Lattimore and György](https://proceedings.mlr.press/v134/lattimore21b.html) for the connection to mirror descent. Equation (8) is the elementary quadratic case of the Markov–Lukács representation. The proposed steps here include tracking the comparator's successful service mass, using the empirical arrival scale in a single-slot guarantee, and balancing hidden preferences against known fast service in the lower bounds. Processor sharing, regeneration, bipartite flows and the information inequalities used above are classical.

The sharp count formula concerns small common slack and a maximum over graphs. Formula (17) evaluates individual graphs in principle and has a very poor dependence on the graph and the slack. It is separate from the conic controller in §3. The latter controls a prefix average. It need not optimize queue regret at a particular late slot, identify an efficient schedule, or deliver a fair delay distribution. Human review and priority remain pending.
