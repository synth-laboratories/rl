# When does varying the number of arms break a regret guarantee?

## 1. Answer and conventions

The displayed pair of rates is **impossible for general action sets** with the arm gaps used by the source. Even two disjoint paths of lengths two and one suffice. This failure holds for all policies, including policies with unlimited computation. It cannot separate two classes of algorithms.

There is an exact boundary for the **leading logarithmic coefficient** if we allow any algorithm. Remove every set strictly containing a feasible set. The coefficient in the question is compatible with adversarial robustness if and only if all remaining sets have the same size. A different law holds if we drop the adversarial requirement. We give an algorithm for the promised stochastic problem that works for *every* family, with a finite-time bound, at most $d$ linear oracle calls per decision and a polynomial-size auxiliary linear program.

We also give a positive FTPL result. For a product of choices among disjoint bundles of arbitrary lengths, independently perturbing each bundle in proportion to its length gives adversarial regret $O(\sqrt{mdT})$ and a logarithmic stochastic bound with explicit length prices. This needs no convex program. The leading term implies the rate in the question whenever the best bundle in each block is a shortest one and the source gaps are positive. A second gap convention, the smallest action gap through each outside arm, leads to a different obstruction. In that convention one needs a size factor even for two paths of comparable lengths.

### Model and the source

Let $\mathcal A$ be a nonempty family of nonempty subsets of $[d]$. Write $m=\max_{A\in\mathcal A}|A|$. A loss vector lies in $[0,1]^d$. The player incurs the sum over the chosen set and observes just those entries. In stochastic statements the vectors are independent and identically distributed over time. Coordinates may be dependent. The unique optimal action is $B$. Write
$$
 \mu(A)=\sum_{i\in A}\mu_i,\qquad
 g_A=\mu(A)-\mu(B),\qquad
 \tau=\max_{j\in B}\mu_j,\qquad
 \delta_i=\mu_i-\tau\quad(i\notin B).
$$
Here $\mu_i$ is the mean of coordinate $i$. Unless stated otherwise we give the source bound its favorable reading by imposing the **order promise** $\delta_i>0$ for all $i\notin B$. Without it, even a unique optimum need not yield a meaningful positive right side. Unused arms can be discarded. If the empty set is feasible, always choose it since losses are nonnegative. The source maximum over the empty set has no specified meaning.

Use expected pseudo-regret, the expected cumulative loss minus the smallest expected cumulative loss of a fixed action. In the stochastic model this is $\mathbb E\sum_{t\le T}g_{A_t}$. In the adversarial model the vector can depend on the past but is set before the current randomization. Our lower bounds need only a guarantee on deterministic loss sequences, applied to an independent random sequence and compared to a fixed action.

[Chen and Honda, Theorem 1](https://arxiv.org/pdf/2506.12490v1#page=6) give an **adversarial** bound. [Chen, Lee, Kim and Honda, §2 and Theorem 4](https://arxiv.org/pdf/2603.11764v1#page=9) give the order gaps above and a stochastic term of order $\sum_{i\notin B}\log(T)/\delta_i$ plus $O(m^3d/\min_i\delta_i)$ for the family of all $m$-subsets. Thus it is important to distinguish a leading coefficient, an additive term and a bound uniform at every horizon. The negative answer below holds even if one allows any finite instance-dependent additive term. Neither cited theorem supplies the catalogue's general premise about every fixed-cardinality family.

## 2. The sharp obstruction

**Theorem 1.** Fix a family. Call an action minimal if it contains no strictly smaller feasible set. There exists a policy with $O(\sqrt{mdT})$ adversarial regret and
$$
 \limsup_{T\to\infty}\frac{\mathbb E\sum_{t\le T}g_{A_t}}{\log T}
 \ \le\ C\sum_{i\notin B}\frac1{\delta_i}                         \tag{1}
$$
on every order-promised instance if and only if all minimal actions have equal size. Here $C$ can be universal. Necessity holds even allowing a family-dependent $C$ and a regret bound $O(T^\gamma)$ on deterministic sequences for any fixed $0\le\gamma<1$. Sufficiency uses the general hybrid FTRL theorem. It is a compatibility statement without the FTPL constraint.

More locally, for any particular minimal $B$, the classification at optima equal to $B$ compares $|B|$ with the **minimum** feasible size. The positive direction uses the same policy for all such $B$. If a family contains only one minimal action it can simply be played on every round.

### Lower bound

Take a minimal $B$ larger than a shortest action. Put
$$
 p_A=|B\setminus A|,\qquad q_A=|A\setminus B|,\qquad
 r=\max_{A\ne B}\frac{p_A}{q_A}.
$$
Every denominator is positive by minimality, and $r>1$. Let $D$ attain the maximum and choose one $i\in D\setminus B$. In the base experiment the coordinates are independent Bernoulli with means $b=1/(2r)$ on $B$ and $1/2+u$ outside, where $0<u\le1/(8d)$. Then
$$
 g_A=q_Au+b(rq_A-p_A)\ge q_Au,\qquad g_D=q_Du.
$$
In particular $B$ is uniquely optimal, and every outside price $\delta_j\ge 1/2-b$ stays bounded away from zero as $u$ decreases. In the alternative experiment decrease just the mean at $i$ by $2q_Du$. Now $D$ beats $B$ by $q_Du$. We only use robustness on the alternative. We do not impose the order promise there.

Let $N_i$ count plays containing $i$, and let $N_B$ count plays of $B$. Denote the transcript laws by $P,Q$ in base and alternative order. By the KL chain rule, conditional play probabilities cancel and
$$
 {\rm KL}(P,Q)=\mathbb E_P N_i\ {\rm kl}(1/2+u,1/2+u-2q_Du)
 \le 32q_D^2u^2\mathbb E_P N_i.                                  \tag{2}
$$
Here $\mathrm{kl}$ is binary relative entropy. The alternative parameter lies in $[1/4,3/4]$, so the usual squared-difference bound follows directly from $\log x\le x-1$. The formula also covers horizon-dependent randomized policies.

If (1) holds then $P(N_B>T/2)\to1$, since each other action costs at least $u$ in expectation. Under $Q$ a fixed optimal comparator gives $\mathbb E_Q N_B\le O(T^\gamma)/(q_Du)$. Indeed the deterministic-sequence bound implies the bound against this comparator by integration. Independence of the new vector from the current action gives the stated count bound. Thus $Q(N_B>T/2)\le O(T^{\gamma-1})$ with the instance fixed. By data processing to this event, using binary entropy at most $\log 2$, the left side of (2) is at least $(1-\gamma-o(1))\log T$. Consequently
$$
 \liminf_{T\to\infty}\frac{\mathbb E_P\sum_{t\le T}g_{A_t}}{\log T}
 \ \ge\ \frac{1-\gamma}{32q_D^2u},                                \tag{3}
$$
since playing $i$ costs at least $u$. This contradicts (1) by taking $u$ small after the coefficient comparison. In the smallest example the paths have costs $1/4+1/4$ and $1/2+u$. The source charges the second path a gap of $1/4+u$.

### Sufficiency and the right general price

For any unique optimum, consider positive prices $z_i$ on outside arms satisfying
$$
                    \sum_{i\in A\setminus B}z_i\le g_A
                 \qquad (A\in\mathcal A).                         \tag{4}
$$
The general constant $C_{\rm sto}$ of [Zimmert, Luo and Wei, Theorem 1](https://proceedings.mlr.press/v97/zimmert19a/zimmert19a.pdf#page=4) is exactly
$$
 \sup_{\alpha_A\ge0}
 \left\{\sum_{i\notin B}\sqrt{x_i}-\sum_A\alpha_A g_A\right\}
 = \frac14\inf_{z\ \mathrm{satisfying}\ (4)}\sum_{i\notin B}\frac1{z_i},
 \qquad x_i=\sum_{A\ni i}\alpha_A.                               \tag{5}
$$
The easy direction uses $\sqrt x-zx\le1/(4z)$. For the reverse direction take the convex program minimizing the right side. After discarding unused arms it has a positive minimizer, since actions bound every coordinate above and vanishing prices have infinite cost. Small positive prices strictly satisfy all constraints except the identity for $B$, which can be deleted. The Lagrangian with nonnegative multipliers $\alpha_A$ has infimum $\sum_{i\notin B}\sqrt{x_i}-\sum_A\alpha_Ag_A$ by minimizing $1/(4z_i)+x_i z_i$ separately. Strong duality gives (5). This is a change of variables for an existing constant.

With the regularizer parameter set to one, that theorem supplies $O(\sqrt{mdT})$ adversarial regret and $O(C_{\rm sto}\log T+m^2/g_{\min})$ stochastic regret, where $g_{\min}$ is the smallest strictly positive action gap. If $B$ is a shortest action then $q_A\ge p_A$ for every $A$ and
$$
 g_A=\sum_{i\in A\setminus B}\delta_i+\tau(q_A-p_A)
      +\sum_{j\in B\setminus A}(\tau-\mu_j).
$$
Thus the source prices themselves satisfy (4) under the promise. A unique optimum must be minimal for nonnegative losses. This proves Theorem 1. Even without the order promise, (4) always permits sufficiently small positive prices.

## 3. What if the gaps refer to entire actions?

A natural substitute is $h_i=\min_{A\ni i}g_A$ for $i\notin B$. Then $h_i/m$ is feasible in (4), giving a leading bound $O(m\sum_{i\notin B}1/h_i)$. The factor $m$ is necessary in general, including for families of unequal sizes. The reason is the classical correlated-path example of [Kveton et al., §6](https://proceedings.mlr.press/v38/kveton15.pdf#page=6). Here are the details with unequal lengths.

Let $m\ge2$. Take a deterministic path of length $m-1$ with each entry $m/(2(m-1))$, and $k\ge1$ disjoint paths of length $m$. On a long path *all* entries equal one fresh coin of mean $1/2+g/m$, independently across paths, with $0<g\le m/8$. Each long path then costs $g$ more than the short one. For each long path separately change its coin mean to $1/2-g/m$. This makes that path uniquely best. Every use of it gives only one coin of information. Repeating (2) with the event of playing the short path more than half the time gives, for any policy satisfying the proposed logarithmic guarantee on these instances,
$$
 \liminf_{T\to\infty} \frac{\mathbb E\sum_{t\le T}g_{A_t}}{\log T}
 \ \ge\ \frac{k m^2}{32g}.
$$
Now the alternative also has unique optimum and positive outside action gaps, so its assumed logarithmic regret gives the event probability $O(\log(T)/T)$. Equivalently, robustness alone on the alternatives costs the factor $1-\gamma$ in this lower bound. But $\sum_{i\notin B}1/h_i=km/g$. This argument imposes no order promise. If the question uses *some* positive prices satisfying (4) instead, the preceding two negative statements do not exclude the corresponding FTPL guarantee. These three notions of gap lead to different questions.

## 4. A stochastic algorithm even when the optimal action is long

**Theorem 2.** Under just the order promise in the stochastic model, for every family there is a single rule with
$$
 \mathbb E\sum_{t\le T}g_{A_t}
 \ \le\ C\log(edT)\sum_{i\notin B}\frac1{\delta_i}.                \tag{6}
$$
One round takes at most $d$ calls to a linear minimization oracle and a linear program of size polynomial in $d$. The program acts on a list of proposed plays and auxiliary boxes. It needs no separation oracle for the full action polytope. This result makes the role of robustness in Theorem 1 explicit. It is a stochastic comparison algorithm, outside the optimization-free FTPL specification.

We prove a deterministic statement about confidence intervals. Let $0\le L_i\le U_i\le1$ and put $w_i=U_i-L_i$. For a vector $c$ use $c(x)=\sum_i c_i x_i$. Identify sets with their incidence vectors. For $x,y\in[0,1]^d$ write
$$
  c(x\setminus y)=\sum_i c_i x_i(1-y_i).
$$
In particular $c(x\setminus y)-c(y\setminus x)=c(x)-c(y)$ even for fractional vectors. The symbol $\mathbf1$ denotes the all-ones vector.

**Decision lemma.** There is one efficiently obtained random play $D$ such that, simultaneously for every ordered optimum $B$ of every mean vector in the box,
$$
 \mathbb E_D\left[g_D+\sum_{i\in D\setminus B}\delta_i\right]
 \ \le\ 16\,\mathbb E_D\, w(D\setminus B).                        \tag{7}
$$
The right side charges only sampled outside arms. The gap and the sum on the left can be quite different, so a confidence rule based on the total cost alone misses an important part of (7).

### Building the list

For each distinct threshold $s$ among the lower endpoints require
$$
 x_i=0\ \text{if } L_i>s,\qquad x_i=1\ \text{if } U_i<s.        \tag{8}
$$
Among feasible actions respecting (8), minimize $(L-w)(x)$ and call a minimizer $D_s$. One oracle call suffices by adding a penalty $2d+1$ per violation, dropping the constant term. If the return violates (8), omit that threshold. If the list is empty, no ordered optimum in the box is possible, and we play any action already returned. In what follows suppose the list is nonempty.

For each retained $t$ allow a fractional challenger $y\in[0,1]^d$ respecting (8) at $t$ and these linear tests,
$$
 (L-w)(D_t)\le (L-w)(y),\qquad
 L(y\setminus D_s)\le U(D_s\setminus y)\quad\text{for every retained }s.
                                                                    \tag{9}
$$
Write $Y_t$ for the resulting polytope. If the true means are covered, $B$ occurs with $t=\max_{j\in B}L_j\le\tau$. Indeed (8) holds since outside means exceed $\tau$. The first test is oracle optimality and the others follow by comparing the true costs of $B$ and each $D_s$ after cancelling shared arms. In particular that threshold cannot have been omitted.

Consider a game with rows $D_s$ and columns $(t,y)$ for $y\in Y_t$. Empty column sets may be ignored. For a row $D$ define
$$
 \begin{aligned}
 H(D,y)&=L(D)-L(y)+w(D\setminus y),\\
 J(D,t,y)&=(U-t\mathbf1)(D\setminus y),\\
 M(D,t,y)&=H(D,y)+J(D,t,y)-16w(D\setminus y).
 \end{aligned}                                                    \tag{10}
$$
Against the true column, $H$ upper bounds the action gap and $J$ upper bounds the sum of outside gaps. Play a distribution with expected $M$ at most zero against all columns. If all $Y_t$ are empty, an arbitrary listed play suffices. One can discard empty sets by linear feasibility tests. For each nonempty $Y_t$ the payoff averaged over the rows is affine in $y$. Dualizing its maximum over that polytope gives just linear constraints with auxiliary dual variables on the row probabilities. Concretely, for $F_ty\le b_t$ including box constraints and averaged payoff $a_t^\top y+c_t$, impose $F_t^\top v_t=a_t$, $v_t\ge0$ and $b_t^\top v_t+c_t\le0$. This uses polynomial space and rational LP arithmetic for rational endpoints.

### Why the list suffices

By linearity we need only consider the finite game of vertices of the $Y_t$. Fix any distribution over these columns. Draw $(s,x)$ from it, proposing row $D_s$. Evaluate that row against an **independent** draw $(t,y)$ from the same distribution. Denote the expected widths by
$$
 a=\mathbb E w(D_s\setminus x),\qquad
 b=\mathbb E w(x\setminus D_s),\qquad
 c=\mathbb E w(D_s\setminus y).
$$
The first two use paired draws. Only $c$ charges actual play against an independent column. The two tests in (9) give
$$
 L(D_s)-L(x)\le w(D_s\setminus x)-w(x\setminus D_s),
 \qquad L(x)-L(D_s)\le w(D_s\setminus x).
$$
Thus $b\le2a$.

For each coordinate write $\alpha=\mathbb E[D_{s,i}(1-x_i)]$, $\beta=\mathbb E[(1-D_{s,i})x_i]$, $p=\mathbb E D_{s,i}$ and $q=\mathbb E x_i$. Then $\alpha\le p\le1-\beta$, $p-q=\alpha-\beta$ and
$$
 p(1-q)-\alpha(1-\beta)=(p-\alpha)(1-\beta-p)\ge0,\qquad
 9\alpha\beta\le (4\alpha+\beta)(\alpha+\beta)\le4\alpha+\beta.
$$
The first inequality in the second chain has slack $(2\alpha-\beta)^2$. Multiply $9p(1-q)\ge5\alpha-\beta$ by $w_i$ and sum. This changes from paired to independent draws at a constant cost,
$$
            9c\ge5a-b,\qquad a\le3c,\qquad
            \mathbb E w(y\setminus D_s)=c+b-a\le c+a.             \tag{11}
$$
In particular $\mathbb E H(D_s,y)\le c+a$.

To bound $J$, fix the draws and let $u=\mathbf1(D_s\setminus y)$ and $v=\mathbf1(y\setminus D_s)$. If $u\ge v$, (8) yields $L(y\setminus D_s)\le tv\le tu$, whence $J\le H$. For this case use the following pointwise upper bound on $H$,
$$
 H\le w(D_s\setminus y)+w(D_s\setminus x)
                     +w(D_t\setminus x)+w(D_t\setminus y).         \tag{12}
$$
Indeed write $L(D_s)-L(y)$ as the three differences through $L(x)$ and $L(D_t)$, applying (9) to the first, second and third differences in that order.

If $u<v$, then $J\le w(D_s\setminus y)+(s-t)u$. When $s>t$, every coordinate carrying $y_i(1-D_{s,i})>0$ has $U_i\ge s$ and $L_i\le t$, so $w(y\setminus D_s)\ge(s-t)v$. The same final bound $J\le w(D_s\setminus y)+w(y\setminus D_s)$ holds when $s\le t$.

The first term in (12) is common to both cases. Add the remaining nonnegative terms from both bounds and average. This gives
$$
 \mathbb E J\le c+a+c+a+(c+a)=3(c+a),\qquad
 \mathbb E(H+J)\le4(c+a)\le16c.
$$
Some row therefore has expected $M\le0$ against the given column distribution. The finite minimax theorem yields the required row mixture, proving (7).

### From widths to regret

For a known horizon take $J_0=\lceil\log_2(4dT)\rceil$. After $n\ge1$ observations use the empirical mean with radius $\sqrt{4J_0/n}$, clipped at zero and one. With no observations use $[0,1]$. The same estimates work with observations rounded to within $1/T$ if we enlarge radii by $1/T$ and round endpoints outwards to multiples of $1/T$. In particular
$$
                w_i\le 10\sqrt{J_0/(n_i+1)}
$$
at a decision with $n_i$ previous observations. The endpoints can be formed by rational comparisons of squares. This gives polynomial bit lengths in $d$ and $\log(2T)$ after rounding. The stochastic result uses standard unit-cost observation and oracle access.

For a fixed arm, at each predictable selection the new observation has its original marginal law conditional on the past. For a fixed sample count one may extend the sequence by fresh independent draws after the horizon. Hence a union bound over $dT$ prefixes and Hoeffding's inequality give probability at most $2dT\exp(-8J_0)$ that any box misses the truth. This reasoning does not assert joint independence across selected arms.

At each round apply (7) conditional on the past when the current box covers the means. When coverage fails, $g_D+\sum_{i\in D\setminus B}\delta_i\le 2d$. The total exceptional contribution to expectation is at most one. Writing $N_i$ for final counts and summing the inequalities gives
$$
 \mathbb E\sum_t g_{A_t}
 \le 1+\mathbb E\sum_{i\notin B}
       \left(320\sqrt{J_0 N_i}-\delta_i N_i\right).
$$
The terms on the right are at most $25600 J_0/\delta_i$ by completing the square. This proves (6). If there are no outside arms, uniqueness forces a single action. The algorithm uses neither the gaps nor the optimal size. One may instead use the current time in place of $T$ for unrounded means, or retain per-time observation precision $1/t^2$ and enlarge each empirical interval by $2/n$ for the accumulated rounding. The exceptional contributions then sum to a universal constant and the same order follows.

The dimension inside the logarithm has a purpose. For $d\ge16$ let the feasible actions omit one arm. In instance $i$, arm $i$ has mean $1/2+\delta$ while all others have mean $1/2$, with $0<\delta\le1/4$ and independent Bernoulli observations. There is a single outside arm, and omitting the wrong arm costs $\delta$. Even with **full** observation of the previous vectors, a uniform random $i$ has mutual information with the first $t-1$ vectors at most $4(t-1)\delta^2$ by comparison to all fair coins. This uses the identity that average KL to a reference equals mutual information plus the KL of the mixture to that reference. Algorithm randomness adds no information. Fano's inequality gives error probability at least $1/2$ while $4(t-1)\delta^2\le(\log d)/4$. Thus worst-case regret is at least a constant times $\min\{\delta T,(\log d)/\delta\}$. At fixed $\delta$ and growing $d$ this rules out a universal finite-time bound with only $\log(eT)/\delta$ and no additional term. It holds already for sets of equal size and is separate from the leading-coefficient obstruction.

## 5. An optimization-free result for unequal lengths

Consider a bandit with finitely many choices, known scales $b_i>0$ and losses in $[0,b_i]$. Set $S^2=\sum_i b_i^2$ and $b_0=\min_i b_i$, using indices starting at one. The same horizon-free algorithm below has
$$
 \begin{aligned}
 R_T&\le C S\sqrt T &&\text{against adaptive non-anticipating losses},\\
 R_T&\le C\sum_{i\ne k}\frac{b_i^2}{g_i}\log(eT)
       +C\frac{S^4}{b_0^2g_{\min}}
       &&\text{for i.i.d. losses with a unique optimum }k.         \tag{13}
 \end{aligned}
$$
Here $g_i$ is the difference of mean *total* costs between choice $i$ and choice $k$, and $g_{\min}$ is its minimum over suboptimal choices. A single choice needs no bound. The absolute constant $C$ can change between displays. We will prove (13) as Theorem 3. The second term is a conservative time-independent price.

At time $t$ use $\theta_t=2\sqrt t$ and fresh independent $X_i=b_i Z_i$, where $\Pr(Z_i\le z)=\exp(-z^{-2})$ for $z>0$. Select
$$
        I_t=\arg\min_i\{\widehat L_{t-1,i}-\theta_t X_i\}
$$
with cumulative estimates initialized at zero. Conditional on history let $p_i$ denote the chance of selecting $i$. For the selected choice draw independent fresh copies of the race until it wins again. Let $G$ count these new trials including the success. Update only its coordinate by $\widehat\ell_i=G\ell_i$. Thus conditional on selection of $i$, $G$ has geometric law of parameter $p_i$ and second moment $(2-p_i)/p_i^2$. The vector estimate is unbiased given the past and the loss vector. Fresh continuous draws can be obtained from independent unit uniforms by the inverse distribution function. This is the usual real-arithmetic model for continuous perturbations.

### Product of bundles

In each block $j$ the player must choose exactly one of a list of disjoint nonempty bundles of sizes $b_{ji}$, taking the union across blocks. The blocks have disjoint ground sets. Additional fixed arms are harmless. These families include paths built by placing sections in series, with an arbitrary number of internally disjoint routes of different lengths in each section. Use (13) independently within each block on the total loss of its chosen bundle. Use the same $G$ for each observed coordinate of that bundle. This is a single FTPL policy on the original space. Give each arm in a bundle its bundle's common $Z_{ji}$, independently across bundles, and use zero for fixed arms. The sum of perturbations in a bundle is $b_{ji}Z_{ji}$. The estimated losses also sum to the required bundle update. Dependence across losses causes no difficulty.

With explicit lists, a single linear oracle call selects the joint action. The geometric trials need only compare the explicitly known scores in the corresponding list. They require no further calls to the oracle. In a block with $n$ choices their expected number is $\sum_i p_i/p_i=n$. Alternatively joint oracle draws can be reused across blocks until all their chosen bundles recur, with expected additional calls at most the sum of list lengths. Geometric resampling has unbounded worst-case runtime. We assert an expected polynomial operation count and, with explicit lists, a deterministic bound of one external linear oracle call per round. We assume the block representation is given.

Summing (13) and using Cauchy–Schwarz gives
$$
 \left(\sum_j\sqrt{\sum_i b_{ji}^2}\right)^2
 \le \left(\sum_j\max_i b_{ji}\right)\left(\sum_{j,i} b_{ji}\right)
 \le md.
$$
The fixed comparator separates over the blocks, as do the mean gaps. If every winning bundle is a shortest one in its block, (4) holds with the source prices on order-promised instances. Applying it to a single change to bundle $i$ gives
$$
        b_{ji}^2/g_{ji}\le \sum_{a\ \mathrm{in\ bundle}\ (j,i)}1/\delta_a
$$
by Cauchy–Schwarz. Thus the leading stochastic rate is the one requested in that case. When a longer bundle wins, (13) still holds with its actual gaps. The example in §3 shows that quadratic length prices for the action gaps are sometimes necessary. The result covers arbitrary positive length ratios, where scaling an entire block by its largest length can lose an unbounded factor in the adversarial estimate.

## 6. The weighted perturbation calculation

The proof uses the standard FTPL potential and geometric resampling framework. For the unweighted case see [Honda, Ito and Tsuchiya](https://proceedings.mlr.press/v201/honda23a.html), [Lee et al.](https://proceedings.mlr.press/v247/lee24a.html) and the two papers in §1. Heterogeneous ranges are also an established model in [multi-scale online learning](https://arxiv.org/abs/1705.09700). Here we measure regret by a common guarantee for all comparators. We give the details needed to handle heterogeneous perturbation scales.

### Potential

Condition on the observations before a round and let $I(L,\theta)$ minimize $L_i-\theta X_i$ for a new race. Define $F_\theta(L)=\mathbb E\min_i(L_i-\theta X_i)$. There are almost surely no ties and the maximum perturbation has finite expectation. Write $p_i(L,\theta)=\Pr(I(L,\theta)=i)$. For a single nonnegative increment $l e_i$, evaluating the old objective at a minimizer of the new one gives
$$
 F_\theta(L+l e_i)-F_\theta(L)\ge l p_i(L+l e_i,\theta).
$$
Consequently the excess of $\langle p,\widehat\ell\rangle$ over this potential increment is at most
$$
        V=\widehat\ell_i\big[p_i(L,\theta)-p_i(L+\widehat\ell_i e_i,\theta)\big]        \tag{14}
$$
when $i$ was chosen. These probabilities integrate a fresh race for the indicated fixed scores.

Set $\theta_0=0$. At fixed $L$ the decrease from increasing $\theta_{t-1}$ to $\theta_t$ is at most $(\theta_t-\theta_{t-1})\mathbb E X_{I(L,\theta_t)}$, by evaluating the earlier objective at the later minimizer. Telescope the potential, using $F_0(0)=0$ and $F_{\theta_T}(\widehat L_T)\le \widehat L_{T,k}-\theta_T\mathbb E X_k$. By conditional unbiasedness, expected regret to any fixed choice $k$ is at most
$$
 \sum_t\mathbb E\left[V_t+
  (\theta_t-\theta_{t-1})\,\mathbb E_X(X_{I(\widehat L_{t-1},\theta_t)}-X_k)\right].  \tag{15}
$$
The inner expectation is over a new perturbation at the pre-round scores. For any event of probability $p$, the tail bound $\Pr(X_i>x)\le b_i^2/x^2$ and integration of $\min(p,b_i^2/x^2)$ give $\mathbb E[X_i\mathbf1_{\rm event}]\le2 b_i\sqrt p$. On $I=k$ the difference in (15) vanishes. The conditional contribution from changing scales is at most $4\sum_{i\ne k}b_i\sqrt{p_i}/\sqrt t$, hence at most $4S/\sqrt t$.

### Stability with unequal scales

Set $h_i=(L_i-\min_j L_j)/\theta$ within this calculation, so $\min_i h_i=0$. For $u>0$ let
$$
 F(u)=\exp\left(-\sum_j\frac{b_j^2}{(u+h_j)^2}\right),\qquad
 B_i=\left(\sum_{j:\ h_j\le h_i} b_j^2\right)^{1/2}.
$$
Here $F$ is the distribution function of $\max_j(X_j-h_j)$. Its use is local to this calculation. The density that the maximum is at $u$ and choice $i$ wins is $2 b_i^2 F(u)/(u+h_i)^3$ by independence. It integrates to $p_i$, since the maximum is positive almost surely.

Increasing just $h_i$ by $z\ge0$ can only increase the distribution function. Keeping the original origin for scores and integrating only over $u>0$ therefore gives
$$
 p_i-p_i(L+\theta z e_i,\theta)
 \ \le\ 3z p_i
 \frac{\int_0^\infty F(u)(u+h_i)^{-4}\,du}
      {\int_0^\infty F(u)(u+h_i)^{-3}\,du}.                         \tag{16}
$$
This uses $a^{-3}-(a+z)^{-3}\le 3z a^{-4}$. Even if the new maximum can be negative, dropping that part of the new winning probability preserves the bound.

**Ratio bound.** The fraction in (16) is at most $1/B_i$, and also at most $1/h_i$ when $h_i>0$. To see the first assertion factor out $\exp(-B_i^2/(u+h_i)^2)$ from $F$. The remaining factor is increasing in $u$. Indeed for $h_j\le h_i$ the difference $(u+h_j)^{-2}-(u+h_i)^{-2}$ decreases, and the remaining reciprocal squares decrease as well. Thus dropping the remaining factor can only increase the average of the decreasing function $(u+h_i)^{-1}$ under the density proportional to $F(u)(u+h_i)^{-3}$. This comparison follows by expanding the nonpositive covariance of oppositely monotone functions on two independent copies under the density without that factor.

After the substitution $v=B_i/(u+h_i)$ the larger average is $1/B_i$ times the mean of $v$ under density proportional to $2v e^{-v^2}$ truncated from above at $B_i/h_i$ (no truncation at zero offset). The untruncated second moment is one, and upper truncation only decreases the mean. The second assertion is pointwise.

On selection of $i$ take $z=G\ell_i/\theta$. From (14), (16) and the geometric second moment, the contribution of this choice to conditional expected stability, including its probability of selection, is at most
$$
             \frac{6 b_i^2}{\theta B_i}.
$$
We may replace $B_i$ by $h_i$ when positive. Order the choices by increasing $h_i$, breaking ties arbitrarily. If $r_j$ is the running Euclidean norm of the first $j$ scales, the denominator $B_i$ at position $j$ is at least $r_j$, and $b_i^2/r_j\le2(r_j-r_{j-1})$ with $r_0=0$. Hence $\mathbb E[V\mid\mathrm{past}]\le12 S/\theta$. Together with (15) this proves the adversarial part of (13).

### Removing the charge for a frequently selected best choice

We need a stronger estimate when all $h_i\ge S$ for $i\ne k$. Then $h_k=0$. Since $F(u)\ge e^{-1}$ for $u\ge S$, direct integration gives for every $i$
$$
   p_i\ge e^{-1} b_i^2/(S+h_i)^2.                                 \tag{17}
$$
In particular, for $i\ne k$ in this regime we have $b_i^2/h_i\le2\sqrt e\, b_i\sqrt{p_i}$. The suboptimal stability terms already have the desired form. Also $p_k\ge e^{-1}$ since all competitors can have $X_i\le h_i$ simultaneously with at least that probability. Write $h=\min_{i\ne k}h_i$. By the union bound,
$$
                   1-p_k\le \sum_{i\ne k} b_i^2/h_i^2.
$$

Increase the best offset from zero to $z$. Couple the two races. If $z\le h/2$, then for a change from $k$ to $i$, conditional on $X_k$, the value $X_i$ must lie in the interval from $X_k+h_i-z$ to $X_k+h_i$. Its density there is at most $16b_i^2/h_i^3$. Thus the drop in winning probability for $k$ is at most $16z\sum_{i\ne k} b_i^2/h_i^3$. For $z>h/2$ use $1\le2z/h$. This latter case requires $G\ge2$ when $z=G\ell_k/\theta$, since $\theta\ge2$ and $b_k\le h$. For $p_k\ge e^{-1}$,
$$
 \mathbb E[G^2\mathbf1_{\{G\ge2\}}\mid I=k]
 =(1-p_k)\left(1+\frac{2}{p_k}+\frac{2-p_k}{p_k^2}\right)
 \le 24(1-p_k)
$$
by the memoryless property. It follows that the contribution of $k$ to expected stability is at most
$$
 \frac{C b_k^2}{\theta}
 \left(\sum_{i\ne k}\frac{b_i^2}{h_i^3}+\frac{1-p_k}{h}\right)
 \le \frac{C'}{\theta}\sum_{i\ne k} \frac{b_i^2}{h_i}.
$$
This includes the selection probability and uses $b_k\le h\le h_i$. On this part of the score space the entire conditional bound in (15) is at most $C\sum_{i\ne k} b_i\sqrt{p_i/t}$.

Let $r_t=\sum_{i\ne k} p_i g_i$. On that same region the last bound is at most
$$
                  \tfrac12 r_t+C'\sum_{i\ne k} b_i^2/(t g_i)
$$
by completing squares. In the other region some $i\ne k$ has $h_i<S$, so (17) implies $r_t\ge a=b_0^2g_{\min}/(4e S^2)$. On this region the global estimate $CS/\sqrt t$ is at most $r_t/2$ once $t\ge (2CS/a)^2$. At earlier times its sum is $O(S^2/a)$. These estimates hold conditional on the past, without assuming the estimates have converged or the identity of the leading choice has stabilized. In the stochastic model $\mathbb E\sum_t r_t=R_T$. Summing in (15) and absorbing half the regret proves (13).

## 7. What the results decide

The source arm gaps cannot be carried unchanged to arbitrary families with the requested robustness. This remains true when they are strictly positive and losses have independent coordinates. A choice of perturbation cannot remove that obstruction. The stochastic guarantee can nevertheless be recovered, with a dimension logarithm, if the order promise is trusted and no adversarial protection is required.

The general FTPL question with feasible prices as in (4) remains distinct. The construction for bundles has no overlap within a block and uses dependence among the perturbations of arms that are always played together. It does not supply an oracle-only best-of-both-worlds algorithm with the corrected prices for arbitrary overlapping routes or matchings. The lower bound does not establish a computational separation between FTPL and FTRL.
