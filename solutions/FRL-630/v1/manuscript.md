# One policy, one duel and a last iterate

## 1. Answer, scope and prior results

**Yes.** For the tabular experiment in FRL-630 one can attain the proposed rate at the current sampling policy, uniformly over the preference matrix. The two responses in each comparison are independent draws from this same policy. No assumption about the support, uniqueness or stability of equilibrium is needed.

The rate has a strong precedent. [Zhang, Theorem 1](https://arxiv.org/pdf/2609.34656v1#page=7) achieves the optimal order up to logarithms for two strategies in a matrix game with observed actions. There is a short simulation for preferences, given below. We therefore make no priority claim for the rate. The main proposal here is a different, direct, single-loop update. It needs two vectors, integer arithmetic and no accuracy phases. We also study how many bits are necessary to store a usable policy when the desired accuracy varies with the response count.

Let $A\ge2$. Given the past, draw $I,J$ independently from $x\in\Delta_A$ and observe a bit $Y$ of conditional mean $P_{IJ}$, where $0\le P_{ij}\le1$ and $P_{ij}+P_{ji}=1$. The algorithm knows both actions. The labels are oriented so that $Y=1$ means that the first wins. Write
$$
 G(x)=\max_i(Px)_i-1/2.
$$
Then $0\le G\le1/2$ since $x^\top P x=1/2$. We measure the policy $x_t$ used for the $t$th comparison **before** observing its result. There is no terminal policy switch. For $A=1$ the answer is zero.

**Proposed performance.** For the algorithm of §2 with the default parameter, define
$$
 L_t=\log(2+A t),\qquad D_t=\log(2+\sqrt{t/A}).
$$
There is a numerical $C$ such that for any $0<\delta<1$, with probability at least $1-\delta$, simultaneously for all $t\ge1$,
$$
 G(x_t)\le C\min\left\{1,\sqrt{\frac{A D_t}{t}}(L_t+\log(1/\delta))\right\}.  \tag{1}
$$
The policy does not take $t$'s terminal value or $\delta$ as input. The expected bound drops the $\log(1/\delta)$ term. In particular this is a $\widetilde O(\sqrt{A/t})$ last-iterate guarantee. A tunable version in §4 gives square-root dependence on the confidence logarithm at a specified scale. Section 5 proves an $\Omega(\min(1,\sqrt{A/t}))$ lower bound inside the preference model. Section 6 shows how to implement the update with $O(A\log(2+At))$ bits at the default setting. Sections 7–9 give lower bounds on memory and upper bounds on policy description length, distinguishing the two tasks.

### 1.1. Relation to the original question

[Munos et al., §§6–7](https://arxiv.org/pdf/2312.00886v1#page=9) study a regularized objective and discuss its implementation for language models. Their [conclusion](https://arxiv.org/pdf/2312.00886v1#page=19) is broader than the specific experiment frozen here. [Swamy et al., Theorem 3.3](https://arxiv.org/pdf/2401.04056v1#page=6) use the uniform average and discuss bandit feedback separately. [Ye et al.](https://arxiv.org/pdf/2402.07314v1#page=6) and [Zhou et al., Theorem 1](https://arxiv.org/pdf/2503.08942v3#page=6) study regularized guarantees. Zhou et al., Theorem 2 on the same page, also obtain an unregularized gap bound with exact updates and an accuracy-dependent positive regularizer. Our result addresses the catalogue's unrestricted finite preference matrix with observed action identities. It gives no claim about generalization across prompts, function approximation or full-sequence model optimization.

### 1.2. What already follows from matrix games

Use the loss matrix $M_{ij}=1/2-P_{ij}$ for the row player. For the row and column distributions $a,b$, Zhang's gap on this matrix is exactly $G(a)+G(b)$ by skew symmetry. Consequently the gap of $(a+b)/2$ is at most half the matrix-game gap.

Draw each response independently from $(a+b)/2$. After observing the bit, tag each response $i$ independently using fresh randomness, assigning tag $a$ with probability $a_i/(a_i+b_i)$ and tag $b$ otherwise. A zero denominator has zero sampling probability. The tag probabilities use only the identities and the current distributions. The fresh coins make the tags conditionally independent of the bit given the identities and history. Each tagged response has the same joint law as a fair tag followed by a sample from that component. When the tags differ, put the $a$ action first and complement the bit if the order changed. Feed $1/2$ minus this oriented bit to Zhang's algorithm. When the tags agree leave its state unchanged. The acceptance indicator has conditional probability $1/2$, the accepted ordered actions have product law $a\otimes b$ and the input payoff has the correct conditional mean. Thus the simulated history satisfies the theorem's experiment. The next played pair has virtual round number one plus the number accepted so far. That count after $t-1$ actual draws is binomial with parameters $t-1,1/2$. A Chernoff bound puts it above $(t-1)/4$ except with exponentially small probability. Zhang's simultaneous event applies at this random index without any independence argument. For evaluation at $t=T$ one may set the source failure probability to $1/(T+1)$ to get the desired expected rate.

This reduction uses [Zhang's Algorithm 1](https://arxiv.org/pdf/2609.34656v1#page=6), with phased parameters, adaptive mixing and constant policy memory. Its derivation in [§3](https://arxiv.org/pdf/2609.34656v1#page=4) motivates the ratio correction below. We give a direct proof to cover a strict single recurrence with no restart and no discarded duels. We use both identities, so results for players who do not observe the other action have different hypotheses.

## 2. A single recurrence with integer rounding

Fix a positive integer $s$ and set $m=s^2$. Use $s=1$ by default. Initialize positive masses $z_i=s/A$ and auxiliary probabilities $u_i=1/A$. In each round $t=1,2,\ldots$ compute
$$
 \tau=\sum_i z_i,\quad x_i=z_i/\tau,\quad r_i=u_i/x_i,\quad
 F=A+\sum_i\lfloor r_i\rfloor,\quad
 h=\frac1{4\tau F},\quad \eta=sh,\quad b_i=\frac{h u_i}{z_i}.
$$
Draw both responses from $x$ as in §1. Form
$$
 L_i^{\rm obs}=\frac{{\bf1}\{I=i\}(1-Y)r_J}{x_i},\qquad
 v_i=\frac{u_i}{(1+mb_i)(1+\eta L_i^{\rm obs})}.                       \tag{2}
$$
Here and below rounding up means using the least multiple of the grid spacing greater than or equal to the input. Write $[a]_t$ for rounding up on the grid of spacing
$$
 \gamma_t=\frac1{A(t+1)^2}.
$$
Update simultaneously by
$$
 z_i^+=[z_i+h u_i]_t,\qquad
 \widehat v_i=[v_i]_t,\qquad N=\sum_i\widehat v_i,\qquad
 u_i^+=\widehat v_i/N.                                                  \tag{3}
$$
Then go directly to the next comparison. The cost and the temporary scalars can all be computed from the old state and two sampled indices. In particular the normalization of $u$ is performed *after* rounding. Both vectors remain positive.

This is a weighted update toward an auxiliary distribution. It never takes a uniform average of the past sampling policies, and $u$ itself is never used to sample either response. In the absence of rounding $x^+=(\tau x+h u)/(\tau+h)$. The older observations affect future play through $u,z$. The rate refers to $x$ in this recurrence, with no separate returned average. The factor $1+mb_i$ is a correction for sampling from $x$ while learning against $u$. The factor $1+\eta L_i^{\rm obs}$ implements a reciprocal loss update. It is related to implicit exploration since
$$
 \frac1{1+\eta L_i^{\rm obs}}=1-\eta\,\frac{L_i^{\rm obs}}{1+\eta L_i^{\rm obs}}.
$$
The correction and bias concern the observations, with no regularization of the equilibrium or reference-policy term in $G$.

## 3. Two conditional calculations

Suppress time indices within a round. Expectations in this section condition on all previous rounds. Set
$$
 g_i=1-(Pu)_i,\quad S=\sum_i r_i,\quad D=\sum_i u_i r_i=\sum_i x_i r_i^2.
$$
We have $\sum_i u_i g_i=1/2$. The elementary bounds
$$
 \max(A,S)\le F\le A+S,\quad
 \tau\ge s,\quad \eta\le1/4,\quad
 mb_i=\frac{m r_i}{4\tau^2 F}\le1/4                                  \tag{4}
$$
hold even for very small $x_i$. Independence of the two actions and the conditional bit law give
$$
 \mathbb E L_i^{\rm obs}=g_i,\qquad
 \mathbb E (L_i^{\rm obs})^2
    =\frac{\sum_j x_j r_j^2(1-P_{ij})}{x_i}\le D/x_i.                   \tag{5}
$$

### 3.1. Normalization

For $y\ge0$, $(1+y)^{-1}\le1-y+y^2$. For $C_i=(1+mb_i)^{-1}$, (4) gives $1-C_i\ge 4mb_i/5$. Hence
$$
\begin{aligned}
 \mathbb E\sum_i v_i
 &\le\sum_i u_i C_i (1-\eta g_i+\eta^2D/x_i)\\
 &\le 1-\eta/2 -(1-\eta)\sum_i u_i(1-C_i)+\eta^2 D S\\
 &\le 1-\eta/2-\frac35\,\frac{mhD}{\tau}+\frac14\,\frac{mhD}{\tau}\\
 &\le 1-\eta/2.                                                       \tag{6}
\end{aligned}
$$
Indeed $\sum_i u_i b_i=hD/\tau$ and $\eta^2 S=m h^2S\le mh/(4\tau)$. This is the variance cancellation. Rounding costs at most $e_t=A\gamma_t$, with $\sum_{t\ge1}e_t\le1$ by comparison with $1/(t(t+1))$. In particular $\mathbb E N\le\exp(-\eta/2+e_t)$.

### 3.2. A comparison with each pure action

Since both roundings go upward, Bernoulli's inequality yields
$$
 \frac{u_i}{N u_i^+}\left(\frac{z_i}{z_i^+}\right)^m
 \le \frac{(1+mb_i)(1+\eta L_i^{\rm obs})}{(1+b_i)^m}
 \le 1+\eta L_i^{\rm obs}.                                             \tag{7}
$$
The conditional expectation is at most $e^{\eta g_i}$. This inequality only needs the first moment, even on extremely rare comparisons. Losing extra precision by rounding the probabilities *after* normalization could invalidate it.

### 3.3. An event valid at every comparison

Use subscripts for time, so $u_{t,i},z_{t,i}$ refer to the state before the $t$th pair. Let $W_t=\prod_{j<t}N_j$, $E_t=\sum_{j<t}e_j$. With the filtration just before each comparison, (6)–(7) show that the following $A+1$ processes are nonnegative supermartingales starting at one:
$$
 U_t=W_t\exp\!\left(\sum_{j<t}\eta_j/2-E_t\right),\qquad
 V_{t,i}=\frac{1/A}{W_t u_{t,i}}
          \left(\frac{s/A}{z_{t,i}}\right)^m
          \exp\!\left(-\sum_{j<t}\eta_j g_{j,i}\right).
$$
These processes are for the proof and need no storage. To see the maximal bound, stop at the first value above $b$ up to a finite time. The stopped expectation is at most one by conditioning each increment. Let the time bound increase to infinity, giving crossing probability at most $1/b$. With probability at least $1-\delta$ all the processes are thus bounded by $(A+1)/\delta$ for all time. Multiplying $U_t V_{t,i}$ and using $u_{t,i}\le1$, $z_{t,i}\le\tau_t$, gives
$$
 \sum_{j<t}\eta_j\big[(P u_j)_i-1/2\big]
 \le 1+\log A + m\log(A\tau_t/s) +2\log((A+1)/\delta).                  \tag{8}
$$

The played vector satisfies
$$
 z_t=\frac{s}{A}{\bf1}+\sum_{j<t}h_j u_j + a_t,
 \qquad a_t\ge0,\quad \|a_t\|_1\le E_t\le1,
$$
where $a_t$ contains the rounding excesses. For any vector of nonnegative mass $b$, the largest possible centered payoff is $b/2$. Thus (8) applies directly to the current distribution:
$$
 \tau_t G(x_t)
 \le \frac{s+1}{2}
 +\frac{1+\log A+s^2\log(A\tau_t/s)+2\log((A+1)/\delta)}s.             \tag{9}
$$
This argument uses the virtual probabilities as a proof device. In every round, the two observed responses have the product distribution specified in §2. Equation (3) updates the state for the next pair.

## 4. Progress in actual rounds

### 4.1. A deterministic bound

Define the scalar function
$$
 \Psi_t=A\log(\tau_t/s)+\sum_i\log(z_{t,i}/(s/A)).
$$
It starts at zero and is at most $2A\log(\tau_t/s)$ by the arithmetic-geometric mean inequality. For $0\le y\le1/4$, $\log(1+y)\ge y/(1+y)\ge4y/5$. The increment of the total mass is at least $h$ and that of mass $i$ is at least $h u_i$. Therefore
$$
 \Psi_{t+1}-\Psi_t\ge \frac{4h}{5\tau}(A+S)\ge \frac1{5\tau^2}.
$$
Using monotonicity of the masses yields
$$
 t-1 \le 10 A \tau_t^2\log(\tau_t/s).                                   \tag{10}
$$
This bounds the number of rounds during which very unequal auxiliary and sampling distributions can impede progress.

For the other direction, $(\tau+h)^2\le\tau^2+1/A$ by (4). Since $v\mapsto\sqrt{v^2+1/A}$ is 1-Lipschitz for $v\ge0$, iteration with the rounding errors gives
$$
 \tau_t\le\sqrt{s^2+(t-1)/A}+1,\qquad \log(\tau_t/s)\le D_t.
$$
There is also a pathwise stability estimate. All increments of $z$ are nonnegative, so normalization gives
$$
 \|x_{t+1}-x_t\|_1
 \le2(\tau_{t+1}-\tau_t)/\tau_{t+1}
 \le2\log(\tau_{t+1}/\tau_t).
$$
Total movement through round $T$ is at most $2D_T$ even on the exceptional event of (8). Each step is bounded by $1/(2A\tau_t^2)+2e_t/\tau_t$, which is $O(D_t/t)$ by (10) for $t>1$.

### 4.2. Consequences

Combining (9) and (10) gives the following bound on the same simultaneous event, with a numerical constant:
$$
 G(x_t)\le C\sqrt{\frac{A D_t}{t}}
           \left(s L_t + \frac{\log(1/\delta)}s\right) .                 \tag{11}
$$
Use the trivial bound for $t=1$. Setting $s=1$ gives (1). Integrating the bound with $\delta=e^{-u}$ over the exponential tail in $u\ge0$ gives the expectation statement. More explicitly the excess above the $s L_t$ term, divided by $C\sqrt{A D_t/t}/s$, has positive part with expectation at most one.

For a specified $T,\delta$, one can initialize
$$
 s=\max\{1,\lceil\sqrt{\log(1/\delta)/L_T}\rceil\}.
$$
At $T$ the parenthesis in (11) is $O(L_T+\sqrt{L_T\log(1/\delta)})$. This tuning is optional. An equivalent dyadic integer choice within a factor of two of the prescribed value has the same order. Neither version needs to test an equilibrium condition, estimate a payoff matrix or set a positive regularizer.

## 5. A lower bound inside the complementary-bit model

The arbitrary matrix lower bound with identical columns does not by itself give a preference instance. Here is a direct test allowing even an arbitrary adaptive choice of each pair. Compare the fair game, in which every bit is fair, to alternative $i$, in which $i$ beats every other action with probability $1/2+\Delta$, reverse comparisons are complementary, and all remaining comparisons are fair. Under alternative $i$ the gap of any policy $x$ equals $\Delta(1-x_i)$.

Let $0<\delta\le1/16$ and
$$
 \Delta=\frac18\min\left\{1,\sqrt{A\log(1/\delta)/t}\right\}.
$$
In the fair experiment set $E_i=\{x_{t,i}\ge3/4\}$, and let $M_i$ count earlier comparisons with exactly one occurrence of $i$. The events are disjoint and $\sum_i M_i\le2(t-1)$. Discard at most one index of event probability greater than $1/2$. Among the remaining indices there is one with $\mathbb E_0 M_i\le 4t/A$, since $A-1\ge A/2$. This index depends only on the algorithm and the fair law.

Let $Q_0,Q_i$ be the laws of all information up to formation of $x_t$, including any independent randomness used by the learner. On each common history the action and output kernels agree. The likelihood ratio therefore factors over the changed bits. The relative entropy in the direction from fair to alternative is
$$
 {\rm KL}(Q_0\|Q_i)
 =-\tfrac12\log(1-4\Delta^2)\mathbb E_0 M_i
 \le3\Delta^2\mathbb E_0 M_i
 \le\tfrac3{16}\log(1/\delta).                                         \tag{12}
$$
If $Q_i(E_i^c)\le\delta$, grouping outcomes according to $E_i^c$ and its complement bounds the left side below by
$$
 Q_0(E_i^c)\log(1/\delta)-\log2
 \ge \tfrac14\log(1/\delta),
$$
a contradiction. The grouping inequality is Jensen's inequality for $x\log x$ on each cell and the subtracted term bounds binary entropy. Thus with probability greater than $\delta$ the gap exceeds $\Delta/4$ on some preference instance. A fixed $\delta$ gives the expectation lower bound. Equation (11) matches the joint dependence on responses, comparisons and confidence up to logarithms in $At$ before the cap.

## 6. Finite arithmetic

The two persistent vectors can be stored as integers. At the start of round $t$ store $A t^2 z_i$ and unnormalized integer weights proportional to $u_i$. Initially use $s$ and one, respectively, in each cell. At the end store $A(t+1)^2z_i^+$ and $A(t+1)^2\widehat v_i$. This works because of the grid in (3). In particular the denominator in the representation of $u$ is just the sum of its new integer weights, even after a long run.

All entries are positive and at most polynomial in $A,t,s$. For the masses use the upper bound in §4. For the other entries use $0<v_i\le1$. Sums of these integers and $F$ are also polynomial since $r_i\le A\tau/s$. Between rounds no accumulated loss, product or precision parameter of increasing bit length other than the stated integers is needed. Each evaluation of a ratio, floor, correction, ceiling or probability in (2)–(3) uses a constant number of rational operations from these integers and their sums. Products and denominators in any one such evaluation still have polynomial magnitude. In particular we sum the **floors** of the ratios, with no common denominator formed for the ratios themselves.

Draw each response by generating an independent uniform integer between one and the sum of the mass entries and locating its cumulative interval. Using enough unbiased bits for the smallest enclosing power of two and rejection outside that interval gives fewer than two attempts in expectation when the sum exceeds one. This uses $O(\log(2+Ats))$ temporary bits. The total working space is $O(A\log(2+Ats))$ bits, with $O(A)$ expected operations per round on words of that order of bit length allowing multiplication, division and independent random words. If the randomness interface delivers single bits instead, charge $O(\log(2+Ats))$ additional expected bit draws per comparison. Extra temporary vectors can be avoided by recomputing ratios and saving the two sampled entries before overwriting coordinates. For $s=1$ and a terminal time $T$, even the entire run fits this bound with $t$ replaced by $T$.

## 7. How many bits must one usable policy carry?

The phrase “constant policy memory” counts whole probability vectors. To see the distinction from a fixed number of bits, consider a separate description problem. Let $B(A,e)$ be the base-two logarithm of the smallest size of a finite list of probability vectors such that every admissible $P$ has an entry with $G(x)\le e$. The list depends on $A,e$ alone. It suffices to specify the index if an encoder knows the game and can search freely. A second quantity $B_{\rm rand}$ is minus the base-two logarithm of the best worst-case success probability of one proposal drawn without knowing the game.

**Proposed two-parameter bounds.** Write logarithms on the right in natural base. For $A\ge3$ and $0<e\le e_0$ for some absolute constant $e_0>0$, we obtain
$$
 B_{\rm rand}(A,e)\asymp B(A,e)\asymp
 \begin{cases}
 A\log\left(2+1/(e\sqrt A)\right), & A e^2\le1,\\[2mm]
 e^{-2}\log^2(2+A e^2),& A e^2\ge1 .
 \end{cases}                                                          \tag{13}
$$
The two expressions agree in order at the junction. For $A=2$, one of the two pure policies is always optimal. Opposite deterministic preferences need disjoint answers for $e<1/4$, so both bit measures equal one in this case. We prove the upper bounds with a list. For the lower bounds we give families of games whose sets of successful policies are pairwise disjoint. A proposal distribution must give at most the reciprocal family size to at least one such set. Conversely a uniform proposal on a successful list gives $B_{\rm rand}\le B$.

There is important prior work on this formulation. [Daskalakis and Papadimitriou, §3](https://arxiv.org/pdf/1102.2280#page=6) analyze oblivious equilibrium search. [Ben Daniel, Theorem 1.3](https://arxiv.org/pdf/2611.24913v2#page=3) and [the accuracy analysis](https://arxiv.org/pdf/2611.24913v2#page=25) give sharper leading coefficients for fixed or slowly shrinking errors in symmetric constant-sum games. In the symmetric strategy restriction, equilibrium error coincides with our $G$. Their stronger lower bound allows general proposed profiles, and their upper bound uses a common strategy. In those regimes we seek no improvement. Equation (13) tracks the dependence through polynomially small errors and very high precision, without leading constants.

For a learner whose policy for a given round can be decoded from $b$ bits of state, a disjoint family of $M$ games implies $2^b\ge M p$ if success probability is at least $p$ in every game. This argument allows extra randomness independent of the game. Fix all such coins including the decoder's coins. The possible states decode to at most $2^b$ policies, each successful on at most one of the games. Averaging this inequality over coins and the uniform game gives the claim, even if observations are random. No payoff table may be made available separately to the decoder. In particular an expected gap at most $e/2$ gives $p\ge1/2$ by Markov's inequality. This bounds working memory from below even for a learner with an arbitrary number of earlier comparisons.

### 7.1. List upper bound from discrepancy

By finite minimax and skew symmetry of $P-{\bf1}{\bf1}^\top/2$ there exists $p$ with $G(p)=0$. We use [Reis and Rothvoss, Theorems 2–3 and the vector balancing bound on pp. 4–5](https://arxiv.org/pdf/2207.03614#page=4). Their approximation uses equal weights with repetitions, [as specified on p. 2](https://arxiv.org/pdf/2207.03614#page=2). Applied to the $A$ columns of $P$ in the unit cube, it gives an empirical distribution $x$ of length $k$ with
$$
 \|P(x-p)\|_\infty\le C_0
 \begin{cases}
 \sqrt{\log(2A/k)/k},&1\le k\le A,\\
 \sqrt A/k,& k\ge A.
 \end{cases}                                                          \tag{14}
$$
Indeed for $j\le A$ the balancing bound is $O(\sqrt{j\log(2A/j)})$, setting both exponents to infinity. For $j>A$ the bound is $O(\sqrt A)$ by the cited reduction to at most $A$ vectors. Substitute these in the dyadic sum $4\sum_{\ell\ge1}{\rm vb}_{k2^\ell}/(k2^\ell)$ of their Theorem 2. The terms up to $A$ are bounded by a geometric series times the first expression. The tail is $O(1/\sqrt A)$ when $k\le A$ and $O(\sqrt A/k)$ otherwise.

List all histograms of length $k$, of which there are $\binom{A+k-1}k$. If $Ae^2\le1$, use $k=\lceil C_1\sqrt A/e\rceil$ with $C_1$ large. The logarithm of the count is $O(A\log(2+k/A))$. Otherwise put $R=Ae^2$ and use $k=\lceil C_2 e^{-2}\log(2+R)\rceil$. For $k\le A$ we have $\log(2A/k)\le\log(2R)$. For $k>A$, $\sqrt A/k\le1/\sqrt k$. Thus in either case a sufficiently large $C_2$ suffices, and the logarithm of the count is $O(k\log(2+A/k))=O(e^{-2}\log^2(2+R))$. The vector approximation ensures $G(x)\le e$.

## 8. A family of preferences encoding a target vector

Fix a real $N\times d$ matrix $H$ with entries in $[-1,1]$. For each target $q\in\Delta_d$ construct a skew payoff matrix $J$ with $d+2N+1$ actions. There are $d$ variable actions, two signed testers for each row of $H$, and one balancing action. The three groups play a cycle. Testers beat variables, variables beat the balancing action, and the balancing action beats testers. A win has payoff $1$, its reverse $-1$, and within a group all payoffs are zero. Replace the tester-versus-variable entries by
$$
 J_{(\ell,\sigma),j}=1+\frac{\sigma}2\big(H_{\ell j}-(Hq)_\ell\big),
 \qquad \sigma\in\{-1,1\}.
$$
Use their negatives in reverse. Entries stay in $[-2,2]$, so $P={\bf1}{\bf1}^{\top}/2+J/4$ is an admissible preference matrix. Extra actions up to $A$ can be exact duplicates of the balancing action. All evaluations use the aggregated distribution on the original groups.

Let the respective masses of the variables, testers and balancing action be $v,w,b$, and write $y$ for the unnormalized subvector of variable probabilities. For a policy of gap at most $e$ the following inequalities hold:
$$
 b-w\le4e,\qquad w-v\le4e,\qquad
 v-b+\tfrac12\|H(y-vq)\|_\infty\le4e.                                 \tag{15}
$$
The first compares to the mixture $q$ of variables, which cancels the tester offsets exactly. The second compares to the balancing action. The third compares to the best signed tester. From the first two, $v\ge1/3-4e\ge1/4$ for $e\le1/48$, and $b-v\le8e$. Thus every successful policy decodes to $p=y/v$ with
$$
 \|H(p-q)\|_\infty\le96e.                                              \tag{16}
$$
In particular, the *same* $H$ and a set of targets separated by more than $192e$ in this seminorm give a disjoint family. The need to carry some variable mass is essential. Without the balancing part, a distribution supported only on testing actions could conceal the target.

### 8.1. High precision, $Ae^2\le1$

For all sufficiently large $A$ take a power of two $d$ with $\alpha A/2<d\le\alpha A$, where $\alpha>0$ is a sufficiently small numerical constant. Take $N=d$ and let $H$ be a sign matrix with $H^\top H=dI$, obtained by doubling with block rows $(H,H)$ and $(H,-H)$ starting at $[1]$. The number of actions fits. Then $\|H x\|_\infty\ge\|x\|_2\ge\|x\|_1/\sqrt d$.

Set $a=\lfloor 1/(1024 e\sqrt d)\rfloor$. Choose $\alpha$ so small that $a\ge16$ throughout this regime. Split the $d$ coordinates into $d/2$ pairs. In each pair put total mass $2/d$ with first-coordinate fraction chosen from $0,1/(a-1),\ldots,1$. Choose words of length $d/2$ with pairwise Hamming distance at least $d/8$. A greedy packing has at least $a^{d/2}/(2^{d/2}a^{d/8})$ words since this bounds the deletion volume per choice by $2^{d/2}a^{d/8}$. Two targets differ in $\ell_1$ by at least $1/(2(a-1))$. Their images under $H$ differ in maximum norm by at least $1/(2(a-1)\sqrt d)>192e$. The log packing size is $\Omega(d\log a)=\Omega(A\log(2+1/(e\sqrt A)))$.

For the bounded range of remaining $A\ge3$ use a three-action cycle with respective winning weights $1,1,\theta$ for $1$ over $2$, $2$ over $3$ and $3$ over $1$, with $\theta\in[1/2,1]$, scaling by $1/2$ around the fair preference. Duplicate actions when needed. The skew matrix has kernel vector $(1,\theta,1)$. For a successful policy $x$, its three unscaled payoffs are at most $2e$ and their weighted sum with this kernel vector is zero, so all are at least $-8e$. In particular $|x_3-x_1|\le8e$ and $|x_2-\theta x_3|\le8e$, giving $|1-(2+\theta)x_3|\le16e$. Thus for small $e$, $x_3\ge1/4$ and $x_2/x_3$ estimates $\theta$ within $32e$. A grid spaced $80e$ gives the required $\Omega(\log(1/e))$ bits in bounded dimension. We may decrease $e_0$ so this range of dimensions occurs only in the high-precision case.

## 9. Lower precision, $R=Ae^2\ge1$

Take $d=N=\lfloor A/4\rfloor$, so $d,N\ge A/5$ for the large $A$ in this regime. Put
$$
 L=\log(2+R),\qquad k=\lfloor c e^{-2} L\rfloor,\qquad
 a=\lfloor d/k\rfloor .
$$
Here $c>0$ is a sufficiently small absolute constant, then $e_0$ is sufficiently small in terms of $c$. This order of choices ensures $k\ge2$, $k\ge c e^{-2} L/2$, $a\ge16$ and $\log a\asymp L$. Indeed $R/(5cL)\le d/k\le R/(2cL)$ and $R/L$ is increasing for $R\ge1$.

Use $k$ disjoint blocks of $a$ variables and choose one variable per block to carry mass $1/k$. Greedy selection gives at least $a^k/(2^k a^{k/2})$ words differing pairwise in at least $k/2$ blocks. There are at most $a^k$ words. We now choose a single $H$ by random independent fair signs.

For any two selected targets $q,q'$, the difference of their expectations against one random row has the law of $k^{-1}\sum_{j=1}^b \sigma_j$ for $k\le b\le2k$ independent signs. We need a lower tail estimate uniform in $k$. Split these $b$ terms into
$$
 r=\left\lceil (512 e)^2 k\right\rceil
$$
blocks of sizes differing by at most one. For $e_0\le1/1024$, $1\le r\le k$ and every block has length at least $k/(2r)$. A length-$l$ sum $Z$ has second moment $l$ and fourth moment $3l^2-2l$. By Cauchy–Schwarz, $l/2\le\mathbb E[Z^2{\bf1}_{Z^2\ge l/2}]\le\sqrt{3l^2\Pr(Z^2\ge l/2)}$. Symmetry gives $\Pr(Z\ge\sqrt{l/2})\ge1/24$. If all blocks succeed, their sum is at least $\sqrt{rk}/2\ge256e k$. Thus each row separates this pair by more than $192e$ with probability at least
$$
 24^{-r}\ge 24^{-1}\exp(-C_3 e^2 k),\qquad C_3=512^2\log 24 .
$$

The probability of a missed pair is bounded by
$$
 \exp\!\left(2k\log a-\frac{N}{24}\exp(-C_3e^2 k)\right).
$$
Choose $c$ so that $C_3c\le1/2$. The subtracted term is at least $A/(120\sqrt{2+R})$. For the first term use
$$
 2k\log a\le \frac{2cA L}{R}\log(R/(2c L)).
$$
The functions $L^2\sqrt{2+R}/R$ and $L\sqrt{2+R}/R$ are bounded on $[1,\infty)$, and $c(1+\log(1/c))$ tends to zero. Hence one fixed smaller $c$ makes the exponent negative throughout this regime. This proves existence of the desired common matrix. By (16) the log cardinality of the disjoint family is $\Omega(k\log a)=\Omega(e^{-2}\log^2(2+R))$. Together with §§7–8 this proves (13).

### 9.1. Streaming consequence and limits

Fix any $\beta>0$. In the range $A\ge3$, $e\le e_0$ and $e\le A^{-1/2-\beta}$, the optimal order of working memory to achieve expected gap $e$ is
$$
 \Theta_\beta\left(A\log\big(2+1/(e\sqrt A)\big)\right)
$$
bits, even allowing unlimited previous feedback in the lower bound. For the upper bound take $s=1$ and $T=\lceil C A e^{-2}\log^3(2A/e)\rceil$ for a sufficiently large absolute $C$. By (1) in expectation this suffices, and $\log(2+AT)=O(\log(2A/e))$. Since $\log(1/(e\sqrt A))\ge\beta\log A$, the implementation of §6 has the claimed size. For the lower bound apply the packing argument at a constant multiple of $e$, decreasing $e_0$ for this corollary if needed. Replacing $e$ by $2e$ changes the order of (13) by only an absolute factor, including near the junction. For bounded dimensions at least three use the cycle argument.

Outside this high-precision range the universal list upper bound may use much less space than the online update. It gives no algorithm for locating the right entry from a stream in that little space. The optimal working memory in the remaining range and the removal of logarithmic losses from the comparison bound are not established here.
