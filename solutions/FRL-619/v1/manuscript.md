# When can a single trajectory give the local variance rate for optimal Q?

**The answer depends on the uniformity required of the burn-in term.** Consider all problems with the same number of states and actions, discount factor, minimum stationary mass and mixing time. Even restricting to unique optima, we show that no estimator has the usual local variance guarantee with a uniform remainder of smaller order than $1/\sqrt T$. This can happen with deterministic rewards and exact mixing after two steps. On the positive side, we give a one-pass method with a remainder of order $1/T$ up to logarithms and an inverse action gap. It needs no prior gap, mixing time or stationary distribution.

We also examine the ordinary Polyak–Ruppert average. At a tie the answer for this particular algorithm depends on how noise propagates through the asynchronous updates. A finite matrix test distinguishes a Gaussian limit at the usual rate from a bias of larger order. The test can distinguish two behavior policies on the same controlled system.

## 1. Definitions, quantifiers and sources

Let $D=SA$ be the number of state-action pairs and $H=(1-\gamma)^{-1}$, $0<\gamma<1$. On each visit to pair $i$ we observe a reward $R\in[0,1]$ and the next state $s'$ with a fixed conditional joint law depending only on $i$. A fixed randomized Markov behavior policy chooses the next action. The pair chain is finite, irreducible and aperiodic, with stationary probabilities $d_i$, minimum $p$ and total variation mixing time $\tau$ at threshold $1/4$, rounded up to at least one. We allow any start. Rewards can be deterministic. We charge one transition per observation.

Write $P$ for the transition from pairs to states, $r$ for mean rewards, $V(q)(s)=\max_a q(s,a)$ and $T_0 q=r+\gamma PV(q)$. The fixed point is $q^*$ with $v^*=V(q^*)$. A deterministic policy $\pi$ also denotes the linear selection $q\mapsto(q(s,\pi(s)))_s$. Put
$$
R_\pi=(I-\gamma P\pi)^{-1},\qquad
\sigma_i^2=\operatorname{Var}_i(R+\gamma v^*(s')),\qquad
b_i=\sigma_i/\sqrt{d_i}.
$$
Define the local variance at a unique optimum $\pi$ by
$$
\nu_\pi=\max_i \sum_j (R_\pi)_{ij}^2 b_j^2,\qquad \nu^*=\nu_\pi .
\tag{1}
$$
This is the largest marginal variance, with **one trajectory step** as unit. The factor $d_j^{-1}$ matters. Section 6 derives its local interpretation. A functional defined as the square of the whole local asymptotic minimax sup-norm risk instead lies between constant multiples of $\nu^*$ and $\nu^*\log(2D)$ at a unique optimum. Our negative conclusion also holds with this more generous convention. At a tie we will distinguish selected-policy variances, their maximum and the risk of the full local problem. Define $\Delta$ to be the smallest strictly positive difference $v^*(s)-q^*(s,a)$, with $\Delta=\infty$ when there is none. A positive gap in this definition allows exact ties.

For a vector $x$ use $\|x\|=\|x\|_\infty$ unless specified otherwise. Bounds with $C,c$ use positive numerical constants that can vary between occurrences. Only in fixed-problem asymptotic arguments may constants depend on the particular instance, as specified there. Logarithms are natural.

### Results

1. **A uniform obstruction.** For $S=2s$, $A=2m$, $\gamma\ge1/2$, with $s\ge2$ and $m\ge s^2$, there are instances with uniform masses and mixing time at most two on which every estimator has worst-case expected error at least
$$
c H\sqrt{\frac{sm\log(2m)}{T}},\qquad T\ge Csm\log(2m).
\tag{2}
$$
Every instance in the comparison has a unique optimum and $\nu^*\le C m(s+H^2)$. When $m=s^2$ and $H=\sqrt s\ge2$, (2) is larger by a factor of order at least $\sqrt s$ than $\sqrt{\nu^*\log(2D)/T}$. The parameters apart from the gaps can remain fixed as $T$ tends to infinity. Thus a bound with a universal leading constant and any gap-independent $o(T^{-1/2})$ remainder depending only on the listed problem sizes cannot hold. Section 3 gives a binary-action obstruction and matching bounds in that family.
2. **Streaming estimation.** There is a block version of variance-reduced asynchronous Q estimation using $O(D)$ real words that at each fixed instance, with $\pi$ the first optimal action in each state in a predetermined ordering, satisfies
$$
\mathbb E\|\widehat q-q^*\|
\le C\sqrt{\frac{\nu_\pi\log(2D)}{T}}+
 C\frac{H^6 (1+H/\Delta)^2\,\tau\, \log^6(8DHT)}{p T}.
\tag{3}
$$
At a tie this is a pointwise guarantee. At a unique optimum the method also attains the full Gaussian limit, including expected sup-norm error. A second version, which retains the maximum and subtracts an empirical uncertainty allowance, satisfies for **any** deterministic optimal $\pi$
$$
\mathbb E\|\widehat q-q^*\|
\le C\min(H,\sqrt{S+1})\sqrt{\frac{\nu_\pi\log(2DH)}{T}}+
 C\frac{H^6 \tau\,\log^6(8DHT)}{pT}.
\tag{4}
$$
Consequently the factor in (4) is necessary up to universal constants in the regime of (2) with $\log H=O(\log D)$, as $T$ grows. The memory model counts input access and output storage in the usual table model, with no ability to replay transitions. The algorithms know $T$.
3. **Local alternatives and ordinary averaging.** At tied instances the maximum version without a penalty has a directional limit, involving one common Gaussian perturbation for all optimal policies. We bound the local minimax risk and give instances where a single-policy benchmark is too small. For the customary averaged one-coordinate recursion with steps proportional to $t^{-\beta}$, $1/2<\beta<1$, §7 gives a noise propagation criterion for the standard Gaussian limit and identifies the alternative error order $T^{-\beta/2}$.

### Attribution and interpretation

[Mou, Pananjady, Wainwright and Bartlett, §7](https://arxiv.org/pdf/2112.12770v2#page=46) ask broadly about instance-dependent guarantees for nonlinear stochastic approximation, including controlled systems. The precise single-trajectory control problem and memory bound are the catalogue formulation. The behavior policy here is fixed. [Khamaru, Xia, Wainwright and Jordan, Theorems 1–2](https://arxiv.org/pdf/2106.14352v1#page=8) give instance bounds with a generative model. In particular their upper statement uses regularity and sample size conditions. [Li and coauthors](https://arxiv.org/pdf/2006.03041v3) already use a reference estimate and variance reduction on a single path. The proposed estimator uses that principle and spends almost all observations on one estimate at the reference. Its final updates estimate differences on small blocks.

A Gaussian leading term in smooth problems is known. See [Li et al.](https://proceedings.mlr.press/v206/li23b.html) for the synchronous case, [Liu, Assumption 1 and Theorem 4](https://arxiv.org/pdf/2509.18964#page=2), [Rubtsov et al., A4](https://arxiv.org/pdf/2604.07323#page=7) and [Liu, Assumption 4.1](https://arxiv.org/pdf/2611.19850#page=12) for asynchronous averaging and quantitative normal approximations. We study a different estimator for the finite-time bounds. Section 7 treats ordinary averaging under possibly singular noise and ties. [Zhang, Huo, Chen and Xie, Theorem 5](https://arxiv.org/pdf/2404.06023#page=21) already describe a square-root bias for constant steps, including a sufficient positive-definiteness condition at ties. Our matrix criterion concerns decaying steps, one observed trajectory and an average of the iterates.

## 2. Uniform oracle bounds fail even without ties

Use states $(j,b)$ with $1\le j\le s$, $b\in\{0,1\}$. There are $2m$ actions $(k,u)$, $1\le k\le m$, $u=\pm1$. The reward is $b$. The next context is independent uniform and the next bit, independently of that context, has mean
$$
\frac12+u\theta_{jk},\qquad |\theta_{jk}|\le1/4.
$$
Under uniform random behavior the pair chain has a uniform stationary law. From any pair, after one step the new action is uniform and independent, so after two steps the pair is uniform. In fact the variation distance after one step is at most $1/4$. We use a stationary start. The observations include the final state.

Write $h_j=\max_k|\theta_{jk}|$ and $\bar h=s^{-1}\sum_j h_j$. Direct substitution in the Bellman equation gives
$$
q^*(j,b,k,u)=b+\gamma(1/2+u\theta_{jk})
                      +\gamma^2 H(1/2+\bar h).
\tag{5}
$$
The optimal rule maximizes $u\theta_{jk}$. The uniform average of all entries is $H/2+\gamma^2 H\bar h$. Thus estimating $q^*$ within $x$ in sup norm estimates $\bar h$ within $x/(\gamma^2H)$.

For any optimal deterministic selector, $P\pi$ assigns at most $1/s$ to any entry. So do its positive powers. Each resolvent row consists of a coordinate vector and a nonnegative vector of mass $\gamma H$ and largest entry at most $\gamma H/s$. The optimal state value is a constant plus $b+\gamma h_j$, of range at most $5/4$. It follows that
$$
\max_\pi\nu_\pi\le Csm (1+H^2/s)
\tag{6}
$$
where the maximum is over optimal selectors. This uses $d_i=1/(4sm)$, including actions that are rarely selected by the optimal policy.

### An exact experiment

The entire trajectory is equivalent to $T$ independent observations of
$$
(j,k,Z),\quad (j,k)\ \text{uniform},\qquad
 \Pr(Z=z\mid j,k)=(1+2z\theta_{jk})/2,\quad z=\pm1.
\tag{7}
$$
Indeed $Z_t=u_t(2b_{t+1}-1)$. Conversely, add independent uniform action signs, a fair initial bit and an independent uniform final context, and recover the remaining bits. This gives all the data, including the rewards. In particular a lower bound in this experiment allows arbitrary history processing and randomization.

Independently for every context, put a single entry equal to a random sign times $a>0$ in a uniform position of its row, leaving the rest zero. Denote the mixture law of the observations by $L_a$ and the all-fair law by $L_0$. The hidden entry and sign stay fixed throughout the trajectory. Each alternative has $\bar h=a$ and a unique optimum. For two independent parameters $\theta,\theta'$ from this prior, the product of their likelihood ratios has expectation under $L_0$ equal to
$$
\left(1+\frac{4}{sm}\sum_{jk}\theta_{jk}\theta'_{jk}\right)^T .
$$
This follows by summing over one fair sign and then using independence. Bound the power by an exponential and average over the priors. In one row the two positions agree with probability $1/m$, in which case the product sign is fair. Hence
$$
1+\chi^2(L_a,L_0)
\le\left(1+\frac{\cosh(4Ta^2/(sm))-1}{m}\right)^s .
\tag{8}
$$
Take
$$
a^2=\frac{sm}{4T}\operatorname{arcosh}\left(1+\frac m{16s}\right),
$$
requiring $a\le1/4$. Then both $L_a$ and $L_{a/2}$ have chi-square divergence from $L_0$ at most $e^{1/16}-1$. Their mutual total variation is less than $1/2$ by Cauchy–Schwarz. Testing at the midpoint of the two possible $\bar h$ values incurs an error probability at least $1/4$ under one mixture. On that event the estimate from (5) errs by at least $a/4$. Therefore some individual member of the two priors has expected Q error at least $\gamma^2 H a/16$. The tied all-fair instance serves only as a reference measure.

When $m\ge s^2$ the inverse hyperbolic cosine above is comparable with $\log(2m)$, proving (2). To see the quantifier issue, first choose $s$ large enough to defeat a proposed universal constant, with $H=\sqrt s$ and $m=s^2$. Next send $T$ to infinity for these fixed sizes. The gaps decrease, while $p,\tau,\gamma,S,A$ are unchanged. Even an additional factor $\sqrt{\log(2D)}$ in the proposed leading bound cannot cover the discrepancy. At fixed sizes the alternatives are also at distance $O(1/\sqrt T)$ from the all-fair center.

## 3. Two actions suffice, and the difficulty can be computed

Take $m=1$ in §2, put $\xi_j=2\theta_{j1}$ and $L_s=\log(2s)$. In this known model family, for $\gamma\ge1/2$ and $T\ge Cs L_s$, the minimax expected Q error has order
$$
\sqrt{s L_s/T} + H\sqrt{s/(T L_s)} .
\tag{9}
$$
This holds even restricting to unique optimal actions. The upper estimate can be computed in one pass using $O(s)$ words. The second term quantifies the cost of estimating an average of absolute means. The methods here draw on [Cai and Low](https://arxiv.org/abs/1105.3039), [Jiao, Han and Weissman](https://arxiv.org/abs/1705.00807) and the analysis of the hypercube in [Meisami](https://arxiv.org/pdf/2612.11476#page=8). We give the details for the particular random-count experiment (7).

The first term is already forced by the differences between the two actions in (5). For large $s$, start with all $\xi_j=a$, and raise just one coordinate to $2a$ with $a=c\sqrt{s L_s/T}$. The relative entropy of each alternative versus the common starting law is at most $C T a^2/s$, by the Bernoulli chi-square bound. The distinct Q vectors are at least $\gamma a/2$ apart in sup norm by the action differences. Fano's inequality for a uniform index gives a testing error bounded below by a positive constant for sufficiently small $c$. For bounded $s$ the corresponding two-point test works with $a=c/\sqrt T$ and also gives the $H$ factor by varying all the coordinates together.

### Moment matching without zero action gaps

For an integer $k\ge1$ we construct two laws on $[-1,1]$ with equal moments through $2k$, all support points of absolute value at least $1/(16k)$, and absolute means separated by $c/k$. Here and below absolute mean of a random variable in a moment construction means the expectation of its absolute value.

Let $N=16k$, $u_j=2\pi(j+1/2)/N$, $0\le j<N$. Give point $u_j$ mass
$$
N^{-1} F_k(u_j)(1\pm\cos(2k u_j)),\qquad
F_k(u)=\frac1k\left|\sum_{\ell=0}^{k-1}e^{\mathrm i\ell u}\right|^2 .
$$
Map it to $\sin(u_j/2)$ times a separate fair sign. These are probability laws. Indeed $F_k$ has constant coefficient one, with the remaining complex coefficients $1-|\ell|/k$ for $0<|\ell|<k$. Multiplying it by $\cos(2ku)$ uses only frequencies of absolute value between $k+1$ and $3k-1$. Every such frequency averages to zero on the grid, also after multiplying by any $\sin^{2h}(u/2)$ with $h\le k$, since the frequencies stay strictly between zero and $N$ in absolute value. Odd moments vanish. The sine is at least $\sin(\pi/(2N))\ge 1/N$.

For $k+1\le l\le 3k$ the grid mean of $\sin(u/2)\cos(lu)$ equals
$$
\frac{1}{2N}\left(\frac1{\sin((l+1/2)\pi/N)}
                   -\frac1{\sin((l-1/2)\pi/N)}\right)
\le -c/k^2.
$$
The equality follows by summing the two half-integer sine progressions. The inequality follows by the mean value theorem since the arguments lie below $\pi/4$. The cosine coefficients of $F_k(u)\cos(2ku)$ are nonnegative and sum to $k$, by evaluation at zero. Thus the laws have the asserted separation.

Use $k=\lceil C_0 L_s\rceil$ and set $\xi_j=a W_j$ independently, with $W_j$ from one common choice of law and $a=c_0\sqrt{s L_s/T}$. The two prior expectations of $s^{-1}\sum_j|\xi_j|$ differ by at least $c a/k$, whereas each random average has standard deviation at most $a/\sqrt s$. All parameters have unique optimal policies with gaps at least $\gamma a/(16k)$.

Condition on the observed contexts. With probability at least $1-s\exp(-cT/s)$ their visit counts are all at most $2T/s$ by the binomial tail bound. For a single context with $n$ visits, the density relative to fair signs is the prior mean of $\prod_{l=1}^n(1+aW Z_l)$. Products of distinct subsets of the $Z_l$ are orthonormal under the reference law. The two densities therefore differ in squared $L_2$ norm by at most
$$
4\sum_{h>2k}\binom nh a^{2h}
\le 4\sum_{h>2k}(e n a^2/h)^h .
$$
By taking $C_0$ sufficiently large and $c_0$ small this is at most $s^{-6}$ on the count event. The conditional mixture laws factor across contexts. Summing their total variation bounds, then allowing failure of the count event, gives total variation less than $1/4$ for large $s$. By Chebyshev's inequality the two random functionals lie within a quarter of the separation of their respective expectations except with probability $O(k^2/s)$. The midpoint test and (5) now give the second lower bound in (9), since $\bar h$ is half that functional. This also proves a lower bound in a fixed local neighborhood after rescaling by $\sqrt T$ with $s$ held fixed.

### A streaming estimate in the binary family

In each context take the first $2n$ visits in two groups of $n=\lfloor T/(4s)\rfloor$. There are enough visits except with probability $s e^{-cT/s}$. Use the zero Q estimate on failure. This adds at most $H s e^{-cT/s}$ to expected error, absorbed by (9) for the indicated range after increasing $C$. Conditional on the context indices the retained signs are independent. The first group means estimate all $\xi_j$ in expected sup norm $O(\sqrt{L_s/n})$ by Hoeffding's inequality. For the common term in (5) we need the more accurate estimate of their average absolute value.

Let $B=8\sqrt{L_s/n}$, and $k$ an even integer of order $c_1 L_s$ with sufficiently small $c_1$ for large $s$. Use a degree-$k$ polynomial $\sum_{h=0}^k a_h z^h$ approximating $|z|$ on $[-1,1]$ to $C/k$ with $\sum |a_h|\le C 3^k$. For example truncate the cosine series of $|\cos u|$ after frequency $k$ and put $z=\cos u$. Two integrations by parts on the smooth intervals give coefficients $O((1+h)^{-2})$, and the Chebyshev recurrence bounds the sum of absolute monomial coefficients of each degree-$h$ cosine by $3^h$.

For one coordinate let $Y$ be its first group mean, $X_1,\ldots,X_n$ the second group signs, and $x=|\xi_j|$. When $|Y|>B/2$ estimate $x$ by $\operatorname{sign}(Y)$ times the second mean. Otherwise use
$$
W=B\sum_{h=0}^k a_h U_h/B^h,\qquad
U_h=\binom nh^{-1}\sum_{|J|=h}\prod_{i\in J} X_i .
$$
Only the two success counts per coordinate are needed. With $l$ plus signs in the second group, the numerator is the coefficient of $z^h$ in $(1+z)^l(1-z)^{n-l}$. The degree-$k$ scratch space for one coordinate can be reused. For bounded $s$ one can use just the absolute sample means.

To check the risk, $\mathbb E U_h=\xi_j^h$ and
$$
\mathbb E U_h^2\le (x^2+h/n)^h.
$$
Indeed for two independent uniform $h$-subsets the shared entries contribute factors one in place of $x^2$. Expand each factor as $x^2+(1-x^2)$ times the appropriate overlap indicator on the second term. A specified set of $l$ entries of the first subset belongs to the second with probability at most $(h/n)^l$. The triangle inequality gives
$$
\|W\|_{L_2}\le C B\,6^k\max(1,x/B)^k
$$
since $k/n\le B^2$. When $x\le B$ its bias is at most $CB/k$. When $x>B$ the chance of taking this branch is at most $\exp(-nx^2/8)$. Its contribution to the absolute bias is bounded by that probability times $\|W\|_{L_2}+x$ by independence. Its contribution to mean squared error is at most the same probability times $(\|W\|_{L_2}+x)^2$. Both are negligible on their respective scales since, for $u=x/B\ge1$, $6^{2k}u^{2k} e^{-8 L_s u^2}\le C e^{-4 L_s u^2}$ for small enough $c_1$.

On the other branch the error from a wrong sign contributes at most $2x\exp(-n(x+B/2)^2/2)$ to absolute bias and $4x^2\exp(-n(x+B/2)^2/2)$ to squared error, in addition to variance at most $1/n$. Thus each combined estimate has absolute bias at most $CB/k$ and mean squared error at most $C B^2 36^k$. Average the estimates. Its standard deviation is at most $C B6^k/\sqrt s\le C B/k$. Substitution in (5) proves (9). The lower and upper calculations in this section use only this particular parametric family.

## 4. One pass and one long reference estimate

The next two sections use the full finite MDP model of §1. Put
$$
L=\log(8DHT),\quad K=\lceil 3HL\rceil,\quad
m=\lfloor T/(8KL)\rfloor,\quad n=T-2Km .
$$
Here $m$ denotes a block length. If $m=0$, output zero. Use $K$ consecutive blocks of length $m$, one of length $n$, then another $K$ of length $m$. In any block $\widehat P$ applied to a vector means accumulating its values at visited next states, with a sum and count per visited pair, then taking row means. We never store a matrix. If any row has no visits in any required block, return zero.

**Pilot.** Start at zero. For each initial block replace the table by the row means of $R+\gamma V(q)(s')$, with $q$ frozen at the preceding table throughout the block. Call the result after $K$ blocks $q_0$. Let $M$ be the smallest row count among these blocks. Define two choices of continuation $\Phi$.

* For (3) select the first action within $10^4 H^2\sqrt{L/M}$ of the pilot maximum in each state. Freeze this policy and let $\Phi q$ be its selection of entries.
* For (4), and for the local limits with a maximum, take $\Phi q=V(q)$.

**Reference.** In the long block record row counts $N_i$, means $g_i$ and empirical standard deviations $\widehat\sigma_i$ with denominator $N_i$ of
$$
R+\gamma(\Phi q_0)(s').
$$
Set $\ell_i=\lambda\widehat\sigma_i/\sqrt{N_i}$, with $\lambda=32\sqrt{\log(2DH)}$ for (4) and $\lambda=0$ otherwise.

**Corrections.** Start at $q_0$. For each final block replace the current table $q$ by
$$
g-\ell+\gamma\widehat P(\Phi q-\Phi q_0).
\tag{10}
$$
Return the last table clipped to $[-H,2H]$. This wider interval simplifies the limit statements at boundary rewards. Each observation updates just the accumulators for its own pair. The table held fixed during a block, the reference, one current table, statewise maxima or choices, counts and running sums take $O(D)$ words. Computing every required maximum once per block gives $O(T+KD)$ arithmetic operations including initializations. One may return zero immediately if $m<D$. No mixing between blocks is assumed.

### Concentration on the path

We give details of the estimates used below. We can restrict to
$$
mp\ge C\tau L^2 .
\tag{11}
$$
Otherwise the second term of (4) alone covers a deterministic error of $2H$ after increasing its constant. This follows from the definitions of $K,m$, also when $m=0$. The same convention applies to (3).

Outside a set of probability at most $C(8DHT)^{-4}$ we use the following bounds on all the blocks, writing $B$ for their length, $N_i(B)$ for their counts and
$$
u=\sqrt{L/(mp)},\qquad w=\sqrt{\tau L^2/(mp)}.
$$
Increasing the constant in (11) makes $w$ arbitrarily small.

* The relative error of $N_i(B)$ about $Bd_i$ is at most $C\sqrt{\tau L^2/(Bp)}\le1/2$ where the last inequality includes the constant. Indeed at spacing $l=\lceil 32\tau L\rceil$ the conditional pair law is within $(8DHT)^{-12}$ of stationarity. This follows by iterating the contraction of total variation by at most $1/2$ every $\tau$ steps for differences of probability laws. Ignore the first $l$ positions in each block. Couple each residue class separately to independent stationary draws, with mismatch probability at most its length times that distance, even from a prescribed block start. Apply the binomial Bernstein bound with exponent $16L$ on each class and sum the deviations. Including the ignored positions gives $C(\sqrt{lBd_i L}+l L)$. The union bound uses at most $T$ nonempty classes across blocks. This proof needs no joint independence of the couplings.
* For a function of the reward and next state fixed at a block's start, of conditional row variance $s_i^2$ and absolute value at most $B_0$, its row mean differs from its row expectation by at most
$$
100\left(s_i\sqrt{\frac{L}{Bd_i}}+\frac{B_0 L}{Bd_i}\right)
\tag{12}
$$
on the event. To see this directly, generate a row's observations by consuming an independent list of draws from its row law, starting new lists at the start of each block. Apply Bernstein with exponent $16L$ to every deterministic prefix length from $1$ to $B$, then use the preceding count event. This allows arbitrary dependence between a count and the observations it counts. We use the constant $100$ throughout. Random size bounds known at the block's start are allowed by conditioning. There are only a constant number of such queries per row per block.
* Write $Y^*=R+\gamma v^*(s')\in[0,H]$. In the long block the empirical standard deviation of $Y^*$ in row $i$ differs from $\sigma_i$ by at most $CH\sqrt{L/(nd_i)}$. Indeed the centered square about the **true** mean has variance at most $H^2\sigma_i^2$. Apply (12) to it and subtract the square of the sample mean error. The resulting absolute error in the variance is bounded by $C(\sigma_i a+a^2)$, $a=H\sqrt{L/(nd_i)}$. If $\sigma_i\le a$ take square roots directly. Otherwise divide by the sum of standard deviations.

All these estimates can be applied to the actual path by a union bound. A function selected for analysis using the true parameters is allowed. For the reference and corrections we can also analyze a parallel hypothetical calculation with a fixed true optimal selector, whether or not the pilot identifies it.

### Reduction to a single perturbation

Because the pilot tables stay in $[0,H]$, (12) and contraction give $\|q_0-q^*\|\le 300 H^2 u$. We used $\gamma^K H\le H e^{-3L}$ for the initial error. On our event $mp/2\le M\le2mp$ by considering a row of mass $p$. Thus all optimal actions are within the pilot tolerance. If $\Delta>C H^2 u$ for a sufficiently large absolute $C$, only the optimal actions are included, and the chosen selector is the fixed $\pi$ of (3). If this condition fails, the second term of (3) covers $2H$ by $\Delta^2\le C H^4L/(mp)$ and $m\ge c T/(HL^2)$ under (11). Henceforth in analyzing (3) we can use $\Phi=\pi$. In both cases $\Phi q^*=v^*$.

On the long block define the centered row sums with **deterministic** normalization
$$
 Z_i=\frac{1}{nd_i}\sum_{t\ {\rm in\ block}}
 {\bf1}_{I_t=i}(R_t+\gamma v^*(s_{t+1})-q_i^*),
 \quad z_i=Z_i-\lambda b_i/\sqrt n,
$$
where $I_t$ denotes the observed pair. For later use we stop each row sum after $\lfloor2nd_i\rfloor$ visits, so these definitions agree on the count event. Let $q_z$ be the fixed point of $q\mapsto r+z+\gamma P\Phi q$.

The reference satisfies
$$
\|g-\ell-r-\gamma P\Phi q_0-z\|\le C H^2 u w.
\tag{13}
$$
In fact, for $Y^*$ the change from empirical mean error to $Z_i$ costs at most $C Huw$ by the count estimate and (12). The mean error for the additional function $\gamma(\Phi q_0-v^*)$ is at most $C H^2 u^2$. Centering a finite sample is an orthogonal projection off the constants. Its normalized Euclidean norm, the empirical standard deviation, changes by at most the sup norm of the perturbation. Therefore
$$
|\widehat\sigma_i-\sigma_i|
\le C(Hu+H^2 u).
$$
Using the relative error of $N_i$ and $\lambda\le32\sqrt L$ gives the required bound for the allowance as well.

Every correction table stays within $C H^3 u$ of $q^*$ on the event. Indeed at $q=q^*$ the residual of (10) has size at most $C H^2u$ by (13), $\|z\|\le C H u$, and the crude bound $2\|q_0-q^*\|$ on the change of the difference term from empirical to population. The block map is a $\gamma$ contraction. Now use (12) at the actual input of each new block. Its difference term has mean error at most $C H^3 u^2$. Thus before clipping the final error relative to $q_z$ is bounded by
$$
\gamma^K\|q_0-q_z\|+C H^4 u w
\le C H^6\tau L^6/(pT)=:B_T.
\tag{14}
$$
Here $\|q_z-q^*\|\le H\|z\|$, and $u w=\sqrt{\tau} L^{3/2}/(mp)$. Final clipping cannot increase the distance to $q^*$. This proves a pathwise approximation on the event. The small exceptional probability costs at most $2H$ times that probability in expected error relative to $q^*$.

## 5. How the noise is amplified

For deterministic weights $a_i$ the sum $\sum_i a_i Z_i$ is a martingale terminal value with increments bounded by $H\|a\|/(np)$ and predictable quadratic variation at most
$$
\frac{2}{n}\sum_i a_i^2 b_i^2 .
$$
Condition just before each reward and transition, when the pair is known. The bound follows from the row stopping rule. In particular for $x>0$, except with probability $2e^{-x}$,
$$
|a' Z|\le 2\sqrt{\frac{x}{n}\sum_i a_i^2 b_i^2}
                      +\frac{2H\|a\|x}{np}.
\tag{15}
$$
For completeness, a zero-mean increment $U$ bounded in magnitude by $B$ has conditional exponential moment at $t\in(0,3/B)$ at most $\exp(t^2\mathbb E_{\rm past}U^2/(2(1-tB/3)))$ by the exponential series. Multiplying the compensated factors by conditional expectation gives the Bernstein bound $\exp(-z^2/(2(v+Bz/3)))$ for an upper tail of size $z$ and deterministic variance bound $v$, using $t=z/(v+Bz/3)$. Zero variances follow directly.

For the policy version, $q_z-q^*=R_\pi Z$. Apply (15) to the $D$ rows of the resolvent. A union bound at $x=\log(2D)+u$ followed by integration over $u\ge0$ yields
$$
\mathbb E\|R_\pi Z\|\le
C\left(\sqrt{\nu_\pi\log(2D)/n}+H^2\log(2D)/(np)\right).
$$
Combining with (14) proves (3). No $\log T$ entered the coefficient of the leading square root.

For the penalized maximum, fix an optimal $\pi$ in the true MDP. Its value under the perturbation is $q^*+R_\pi z$, so
$$
R_\pi z\le q_z-q^*\le H\|z_+\|\,{\bf1}.
\tag{16}
$$
The upper bound follows by bounding above each reward increase by $\|z_+\|$. Every row of $R_\pi$ has support size at most $S+1$, since after the first move only one action per state is used. Its mass is $H$. Since $(R_\pi)_{ii}\ge1$, every $b_i\le\sqrt{\nu_\pi}$. Consequently
$$
\|R_\pi b\|\le \min(\sqrt{S+1},H)\sqrt{\nu_\pi}
$$
by Cauchy–Schwarz or the row sum bound. This controls the negative side of (16).

To control overshoot without a factor of $H$ in the leading term, set $x_0=4\log(2DH)$. At $x=x_0+u$, (15) applied to coordinate vectors gives
$$
\Pr\left\{\|z_+\|>
 2\sqrt{\nu_\pi u/n}+2H(x_0+u)/(np)\right\}\le 2D e^{-x_0-u}.
$$
Here $2\sqrt{x_0}\le\lambda$. Integrating this inequality gives
$$
H\mathbb E\|z_+\|\le C\left(\sqrt{\nu_\pi/n}+H^2 x_0/(np)\right)
$$
since $2HD e^{-x_0}\le1$. This proves (4) by (14). The support calculation is why the price in states can be $\sqrt{S+1}$ even for very large action sets.

### One algorithm when the optimum is unique

The preceding versions can also be combined for unique optima of unknown gap. If the pilot lists are singletons in all states, use the policy version. Otherwise use the penalized maximum. On the good event every list contains all optimal actions. Thus (4) holds for the combined estimator, by bounding its two branches separately without conditioning the leading noise on the choice. For a unique optimum satisfying the gap condition of §4 only the first branch is used on this event, giving (3). If the condition fails, use the same deterministic bound as in §4. This gives both guarantees simultaneously for every unique optimum. At exact ties (3) continues to apply to the separate method which always selects the first near-maximizer.

## 6. The local experiment at and away from a tie

Here we fix the center MDP, its behavior and a common initial pair law. The comparison is in the usual statistical model with unrestricted conditional reward and transition observations, including their dependence within a row. Write $\mathcal P_*$ for the deterministic policies choosing optimal actions at every state. Define the vector function
$$
F(x)_i=\max_{\pi\in\mathcal P_*}(R_\pi x)_i .
\tag{17}
$$
The maximizing policy can be common to every coordinate by the Bellman equation restricted to optimal actions. This map is $H$-Lipschitz. Let $B$ denote the diagonal matrix of the $b_i$, and $G$ a vector of independent standard normals on the coordinates where $b_i>0$. Write $B G$ with zeros inserted on the others.

### The limiting risk

Consider all sequences of row laws approaching the center in total variation with row errors $O(T^{-1/2})$ and for which
$$
\sqrt T (T_{0,T}q^*-q^*)\to h .
$$
Here $T_{0,T}$ is the true Bellman operator for the perturbed rows. Let $q_T^*$ be their optimum. The estimator (10) with a maximum and no penalty satisfies
$$
\sqrt T(\widehat q-q_T^*)\ \Longrightarrow\ F(h+BG)-F(h)
\tag{18}
$$
with convergence of expected norms. For a unique optimum the same limit holds for the methods attaining (3). For exact ties at the center, the fixed first-selector procedure at the unperturbed center has limit $R_\pi BG$. Its behavior on local alternatives need not agree with (18).

To prove this, finite-state mixing and minimum masses are bounded uniformly for all sufficiently close kernels. For example, take a fixed power for which the maximum variation distance between two starting rows is strictly less than one and use continuity of that power. The contraction proves continuity of the stationary law as well. Empirical visit proportions converge to the center proportions, by the count bound. The untruncated $\sqrt T Z$ at the true perturbed optimum has limiting covariance $B^2$ and a Gaussian limit since $n/T\to1$, its martingale increments are $O(T^{-1/2})$ and the sum of conditional covariances converges in probability to $B^2$. Stopping is immaterial with probability tending to one. The same argument works for centered row sums at $q^*$ in place of $q_T^*$.

One elementary form of the martingale limit used here and below is as follows. In any fixed scalar projection let the increments $X_j$ have deterministic bounds with maximum tending to zero and bounded sum of squared bounds. If the sum of predictable variances tends to a constant $v$ in probability, the characteristic functions tend to $e^{-t^2v/2}$. Indeed replace each $e^{\mathrm it X_j}$ by $e^{\mathrm it X_j+t^2\mathbb E_{j-1}X_j^2/2}$. The conditional expectations of the factors are one up to summable errors of total order at most a constant times the largest bound, by Taylor expansion. Every partial product has bounded modulus. Telescoping proves convergence of the expectation of the product to one. The real compensator converges to the constant in bounded mean, giving the assertion. Applying this to all projections proves the vector limit.

The true and perturbed-by-$Z$ fixed points are within $O_{\Pr}(1/\sqrt T)$ of $q^*$ by contraction. With probability tending to one all maximizing actions there are center-optimal. Subtract $q^*$ and multiply by $\sqrt T$. The two Bellman equations then have the same maximum restricted to these actions. The transition matrix can be replaced by the center matrix at cost $o_{\Pr}(1)$ on bounded sets of scaled errors. Their additive terms are respectively $h+o(1)$ and $h+\sqrt T Z+o(1)$. Stability by contraction and (14) give (18). Clipping to $[-H,2H]$ is inactive with probability tending to one. The stopped increment variance bound, the exceptional probability in §4 and (14) give bounded second moments of the scaled errors, hence convergence in mean of the norms in the sense of convergence of expectations. At a fixed tie the same proof for the fixed selector uses a linear map. At a unique optimum the selector in §4 is unchanged with probability tending to one, also for local alternatives.

In particular the risk in (18) is bounded above uniformly in $h$ by
$$
W=\mathbb E\max_{\pi\in\mathcal P_*}\|R_\pi BG\|
\le\sqrt{2\log(2D|\mathcal P_*|)\max_{\pi\in\mathcal P_*}\nu_\pi}.
\tag{19}
$$
The first inequality uses a common perturbation for every policy, the second the Gaussian exponential moment. There is also the bound $W\le H\sqrt{2\log(2D)\max_\pi\nu_\pi}$, by the row sums and $(R_\pi)_{ii}\ge1$.

### Exact local minimax interpretation

For precision, take neighborhoods consisting of conditional row densities relative to the center with $|dP_{i,T}/dP_i-1|\le C/\sqrt T$ almost surely. Here $P_i$ denotes the joint row law, with the same behavior policy throughout. Take minimax expected sup-norm error times $\sqrt T$, then a lower or upper limit as $T\to\infty$, then $C\to\infty$. For this local comparison the procedures may know the center. Both limits equal
$$
\lim_{M\to\infty}\inf_g\sup_{\|v\|\le M}
 \mathbb E\|g(v+G)-F(Bv)\|.
\tag{20}
$$
The vector $v$ has one coordinate per positive variance. If there are none the value is zero. This formulation does not assume smoothness of the maximum.

For the upper bound fix $C$. The shifts $\sqrt T (T_{0,T}q^*-q^*)$ are bounded, and zero on the zero-variance rows. They thus equal $Bv_T$ for bounded $v_T$. Estimate $Bv_T$ by the row averages of $Y^*-q_i^*$ times $\sqrt T$, setting missing rows to zero. On each subsequence where $v_T\to v$, division by the positive $b_i$ gives a statistic converging to $v+G$ by the preceding martingale argument and the count bound. Also $\sqrt T(q_T^*-q^*)\to F(Bv)$. Choose any compact parameter cube containing the possible $v_T$. In its Gaussian problem one can clip the output to a common bounded cube containing the targets and smooth it by convolution with a small centered Gaussian. Jensen's inequality bounds the risk of the smoothed rule by the risk with a slightly increased observation variance, an arbitrarily small change uniformly by total variation of the Gaussian densities. Apply this bounded continuous rule to the statistic and add the rescaled output to $q^*$. Subsequence compactness gives the claimed upper bound.

Conversely, for a fixed finite set of $v$ in that cube, take row densities
$$
1+\frac{v_i(Y^*-q_i^*)}{\sqrt{T d_i}\,\sigma_i}
$$
on the positive-variance rows, and density one elsewhere. These are admissible for large enough $C,T$, and give the shift $Bv$ exactly. The log likelihood relative to the center equals
$$
v' G_T-\|v\|_2^2/2+o_{\Pr}(1)
$$
jointly on the finite set. Indeed $G_T$ is the sum over visits of the standardized terms $(Y^*-q_i^*)/(\sqrt{Td_i}\,\sigma_i)$ in the respective coordinates. It converges to $G$ by the martingale calculation. The sum of squared terms per coordinate tends to one by the count and row bounds. The cubic remainder is $O(T^{-1/2})$. Actions and starting law contribute no likelihood factor. The likelihood ratios have bounded second moments by conditioning one step at a time, since the per-step conditional second moments are at most $1+C^2/T$.

For any prior on this finite set the Bayes risk converges to its Gaussian counterpart. In the expectation under the center, minimize the prior-weighted sum of distances to the scaled targets times the corresponding likelihood ratios. Outputs are restricted to a compact cube by clipping. The minimum is continuous in the likelihood vector and targets and bounded by a constant times the sum of likelihoods, giving convergence by uniform integrability. Finite output grids approximate the minimum uniformly in expected risk, so no selection issue is involved. On a finite parameter set the supremum of Bayes risks equals minimax risk by separating the convex closure of achievable risk vectors plus the positive orthant from a lower constant vector. Randomization is dispensable by convexity. Finally finite nets approximate the entire Gaussian cube problem, since clipped risks are uniformly continuous in $v$ by continuity of Gaussian shifts in total variation and Lipschitzness of $F$. This proves (20).

At a unique optimum (20) equals $\mathbb E\|R_\pi BG\|$. The observation itself gives the upper bound after application of $R_\pi B$. For the reverse use a centered Gaussian prior with covariance $a^2 I$. Posterior symmetry and convexity give the posterior mean as a Bayes decision, with risk $a(1+a^2)^{-1/2}\mathbb E\|R_\pi BG\|$. Truncating that prior to cubes approximates this Bayes risk. Indeed the bounded decisions for the truncated problems have norm at most a constant times the cube radius, so their integrated losses outside the cube vanish at fixed $a$ by Gaussian tails. Let the radius and then $a$ tend to infinity. The largest-variance coordinate gives the lower bound $\sqrt{2\nu_\pi/\pi}$ and (19) gives the matching upper bound up to a logarithm. The estimator attaining (18) needs no knowledge of the center.

At the all-fair center of §2 the alternatives used there are in the density neighborhoods for fixed $s,m$ and sufficiently large $C$. Thus the local risk can exceed the single-policy scale even when that scale is maximized over all optimal policies. For $m\ge s^2$, (6), (19), $|\mathcal P_*|\le (2m)^{2s}$ and (2) give local risk of order $H\sqrt{sm\log(2m)}$ for $\gamma\ge1/2$, using the smaller of the two bounds in (19). For $m=1$, the second lower bound in (9) applies locally as well. The upper bound in (9) was for the structured family alone.

### A binary center where the Gaussian maximum is too large

At the all-fair binary center we can also obtain the **full** local rate, allowing arbitrary bounded density tilts of the row laws. In (20) every positive noise scale equals $\gamma\sqrt{s}$. The transition next state is uniform, so
$$
F(h)_i=h_i+\frac{\gamma H}{2s}\sum_{l=1}^{2s}\max(h_{l,+},h_{l,-}).
$$
The first term can be estimated by its noisy observation with expected maximum error at most $C\sqrt{s L_s}$. The second is a scaled average of half-sums and absolute half-differences. The average half-sum has standard deviation bounded by a constant. Divide each observed half-difference by its standard deviation $\gamma\sqrt{s/2}$. We have $2s$ independent unit-variance normal observations of arbitrary means. Their average absolute mean can be estimated to expected absolute error $C/\sqrt{L_s}$ by the Gaussian version of the polynomial method of §3.

Here are details to check uniformity for unbounded means. For each observation add and subtract the same independent standard normal to obtain two independent observations of variance two. Divide both by $\sqrt2$, correcting by $\sqrt2$ at the end. Use the same branch rule with $B=8\sqrt{L_s}$, and use the degree-$h$ probabilists' Hermite polynomial at the second observation in place of $U_h$. Its expectation at mean $\mu$ is $\mu^h$. Its second moment is
$$
\sum_{l=0}^h \binom hl^2 l!\,\mu^{2(h-l)}
\le(\mu^2+h)^h
$$
by comparing coefficients in the Gaussian expectation of two generating functions $\exp(tX-t^2/2)$ and using $\binom hl l!\le h^l$. All branch bounds of §3 apply with $n=1$ by the normal tail inequality, including $k\le B^2$. Averaging and undoing the scales therefore gives local risk at most
$$
C\left(\sqrt{sL_s}+H\sqrt{s/L_s}\right).
$$
The local alternatives of §3 give both lower terms. The first uses $a=c\sqrt{s L_s/T}$ and thus also stays in a fixed density neighborhood after scaling. This proves the order in the full local experiment. In contrast the maximum in (19) has expectation at least $cH\sqrt s$ from the expected maximum of each pair of independent normals and (17). Thus even at an elementary mixing center with two actions the natural estimator in (18) can pay a factor of order $\sqrt{\log s}$ when $H\ge\sqrt s\log(2s)$. The comparison uses center-aware local minimax risk, with no claim of a single estimator attaining (20) uniformly over nearby centers.

## 7. Which ties obstruct ordinary averaging?

Here we analyze the usual asynchronous Q recursion, with a common time-dependent step $\alpha_t=c(t+t_0)^{-\beta}$ in $(0,1]$, $1/2<\beta<1$, and deterministic finite initialization. At time $t$ update only entry $I_t$, by adding
$$
\alpha_t\left(R_t+\gamma V(q_t)(s_{t+1})-q_t(I_t)\right).
$$
Average $q_1,\ldots,q_T$. All constants in this section may depend on the fixed instance and steps. The following criterion uses no Gaussian or nonsingularity assumption on rewards.

Choose any deterministic optimal selector $\pi$. Write
$$
D_0=\operatorname{diag}(d),\quad
A_0=D_0(I-\gamma P\pi),\quad
\Gamma=\operatorname{diag}(d_i\sigma_i^2).
$$
Let $e_i$ denote a standard basis vector. For each state $s$ and each optimal action $a$ there, set $l=e_{(s,a)}-e_{(s,\pi(s))}$. Test
$$
l' A_0^j e_i=0
\quad \text{for all such } l,\quad
\sigma_i>0,\quad 0\le j<D .
\tag{21}
$$

**Averaging criterion.** If (21) holds, the average centered at $q^*$ and multiplied by $\sqrt T$ converges to $R_\pi BG$, with convergence of expected norms after scaling. If (21) fails, the expected sup-norm error is of order $T^{-\beta/2}$. In this case with probability tending to one the average error norm is at least $c' T^{-\beta/2}$ for some $c'>0$. In particular root-$T$ tightness fails. The dichotomy is independent of the selector used for the test.

The matrix powers describe how a shock at a noisy entry reaches action differences at an optimal tie. Testing only the first shock, or only the final resolvent, can miss a transient difference.

### Comparing three recursions

Put $E_t=q_t-q^*$, $U(x)=V(q^*+x)-v^*$, and $f(x)=D_0(\gamma P U(x)-x)$. The deterministic map $x\mapsto x+\alpha f(x)$ is monotone and has sup-norm Lipschitz constant at most $1-p(1-\gamma)\alpha$ for $0\le\alpha\le1$. This holds also with $U(x)$ replaced by $\pi x$. The common martingale innovation is
$$
\xi_{t+1}=e_{I_t}(R_t+\gamma v^*(s_{t+1})-q_{I_t}^*).
$$
Use the filtration through the current action before observing the transition. The conditional covariance is $\sigma_{I_t}^2 e_{I_t} e_{I_t}'$. Compare the true errors with two recursions starting at zero,
$$
X_{t+1}=X_t+\alpha_t f(X_t)+\alpha_t\xi_{t+1},\qquad
Y_{t+1}=(I-\alpha_t A_0)Y_t+\alpha_t\xi_{t+1}.
\tag{22}
$$
All three processes are uniformly bounded by deterministic constants. For the first this follows from the convex update and bounded rewards, for the others from contraction and bounded innovations. We will show, using $(\mathbb E\|Z\|^2)^{1/2}$ as the vector $L_2$ norm, that
$$
\|E_t\|_{L_2}+\|X_t\|_{L_2}+\|Y_t\|_{L_2}=O(\sqrt{\alpha_t}),
\qquad \|E_t-X_t\|_{L_2}=O(\alpha_t).
\tag{23}
$$

Here are details for the Markov noise. In addition to $f(E_t)$ and $\xi_{t+1}$ the true increment divided by $\alpha_t$ has a martingale difference bounded by $C\|E_t\|$ from replacing $U(E_t)(s_{t+1})$ by its conditional mean, and the term
$$
g(E_t,I_t),\qquad
g(x,i)=e_i(\gamma P U(x)-x)_i-f(x).
$$
With $K_0$ the behavior kernel on pairs, $J(x,\cdot)=\sum_{k\ge0}K_0^k g(x,\cdot)$ exists, is Lipschitz in $x$ and vanishes at zero. Indeed each function of the pair is centered under $d$, as are its differences for two parameters. Geometric convergence gives a summable bound on the Lipschitz constants of the terms. Thus $g=J-K_0J$. Along the path write this as the difference $J(E_t,I_t)-J(E_t,I_{t+1})$ and a further martingale difference bounded by $C\|E_t\|$.

For clarity take a window of steps inside $[\lfloor n/2\rfloor,n)$ whose sum of stepsizes is at most two. Over all prefixes of this window the weighted sum of the differences of $J$ is $O(\alpha_n)$ in absolute norm. To telescope, use boundedness at the endpoints, monotonicity of the steps, $\|E_{t+1}-E_t\|\le C\alpha_t$ and $\sum \alpha_t^2=O(\alpha_n)$ there. By the martingale maximal inequality in each coordinate, the $L_2$ norm of the largest partial sum of the weighted martingale terms, including $\xi$, is $O(\sqrt{\alpha_n})$.

On such a window compare a perturbed recursion with its deterministic version from the same starting point. If the largest partial sum of the additive perturbations has norm $M$, the discrepancy through the window is at most $M\exp(2\operatorname{Lip}(f))$, by summing the difference equation and iterating the resulting scalar inequality. The same comparison works for two recursions with common additive innovations, by starting a copy with just the common innovations. Their initial discrepancy propagates by contraction. Partition the half interval greedily into windows of total stepsize between one and two, followed by a possible shorter remainder. Complete windows contract initial differences by a fixed factor strictly below one. Their number grows at least as a positive multiple of $n^{1-\beta}$. Summing the geometric bounds proves the first part of (23) for all three processes, using the linear analogue for $Y$.

Now omit $\xi$ from the noise estimate. The remaining martingale terms have expected squared norm $O(\alpha_t)$ before weighting by the first part of (23), so the maximal partial sum on a window is $O(\alpha_n)$ in $L_2$. Use the common-innovation comparison for $E$ and $X$ and the same telescoping estimate. This proves the second part of (23).

### The linear recursion and the test

Let
$$
\Sigma=\int_0^\infty e^{-u A_0}\Gamma e^{-u A_0'}\,du .
$$
The integrand decays exponentially by the Euler contraction above. We use
$$
Y_t/\sqrt{\alpha_t}\ \Longrightarrow\ N(0,\Sigma),
\qquad
\frac1{\sqrt T}\sum_{t=1}^T Y_t\ \Longrightarrow\ R_\pi BG .
\tag{24}
$$
To see the first limit, expand (22). The coefficient of $\xi_{j+1}$ in the normalized iterate is
$$
W_{tj}=\frac{\alpha_j}{\sqrt{\alpha_t}}\prod_{l=j+1}^{t-1}(I-\alpha_l A_0).
$$
For $j<t/2$ these are exponentially small in $t^{1-\beta}$ up to polynomial factors. For later $j$ they are bounded by $C\sqrt{\alpha_t}\exp(-c'(t-1-j)\alpha_t)$. On $(t-1-j)\alpha_t\le M$ for fixed $M$, the weights divided by $\sqrt{\alpha_t}$ uniformly approximate $e^{-(t-1-j)\alpha_t A_0}$. Indeed the steps there have ratio to $\alpha_t$ tending uniformly to one, and the sum of squared steps tends to zero, so the product expansion of the exponential has vanishing error. Hence $\sum_j W_{tj}\Gamma W_{tj}'\to\Sigma$ by Riemann sums and the exponential tail. Replacing $\Gamma$ by the actual conditional covariances gives a difference tending to zero in $L_2$. For each entry the centered functions of $I_j$ have cross moments bounded by $C\rho^{|j-k|}$ for some $\rho<1$ by mixing, including a nonstationary start. The second moment of the weighted error is bounded by $C\max_j\|W_{tj}\|^2\sum_j\|W_{tj}\|^2=o(1)$, using any fixed matrix norm. Apply the martingale argument of §6.

For the second limit sum the recursion after dividing by $\alpha_t$. The weighted differences $\sum_{t=1}^T(Y_{t+1}-Y_t)/\alpha_t$ are $O(T^{\beta/2})$ in $L_2$ by summation by parts, (23) and $1/\alpha_t-1/\alpha_{t-1}=O(t^{\beta-1})$. The ordinary martingale sum normalized by $\sqrt T$ tends to $N(0,\Gamma)$ by the occupation law. Multiplying by $A_0^{-1}=R_\pi D_0^{-1}$ proves the claim and gives bounded second moments of the normalized averages.

The contrasts in (21) have variance $l'\Sigma l=0$ precisely when (21) holds for them. Indeed the integral is a sum of squares with positive weights on the noisy columns. Continuity and the Taylor coefficients of the exponential give the equivalence with all powers, and Cayley–Hamilton reduces it to $j<D$. Also each $\xi_{t+1}$ is supported on the noisy coordinates almost surely. Thus if (21) holds, $Y_t$ has equal entries on every optimal tie at every time, exactly, by its product representation.

### The two outcomes

Define $h(x)=U(x)-\pi x\ge0$. If (21) holds, $h(Y_t)=0$ whenever $\|Y_t\|<\Delta/2$, and always $\|h(Y_t)\|\le2\|Y_t\|$. Hence $\mathbb E\|h(Y_t)\|=O(\alpha_t)$ by (23), also when all actions are optimal. Comparing the nonlinear update to the linear update at $Y_t$ gives
$$
\mathbb E\|X_{t+1}-Y_{t+1}\|
\le (1-c'\alpha_t)\mathbb E\|X_t-Y_t\|+C\alpha_t^2 .
$$
Iteration over the last half interval yields $O(\alpha_t)$, by bounding the sum of the steps times subsequent contractions by $1/c'$. The average of the errors in both comparisons is then $O(T^{-\beta})$ in expected norm. This is negligible at the root-$T$ scale, proving the first case by (24).

If (21) fails choose a violating contrast $l$ in state $s$. Let $D_t=X_t-Y_t$. The identity
$$
D_{t+1}=(I-\alpha_t A_0)D_t+\alpha_t D_0\gamma P h(X_t)
$$
shows that $D_t\ge0$ entrywise. In particular
$$
(l'Y_t)_+\le h_s(X_t)+D_t(s,\pi(s)).
\tag{25}
$$
There is an incoming row $i$ with $P_{is}>0$ by irreducibility. Summing the $i$th coordinate of the identity, using nonnegativity and monotonicity of $1/\alpha_t$, gives
$$
d_i\gamma P_{is}\sum_{t=1}^T h_s(X_t)
\le D_{T+1}(i)/\alpha_T + \sum_{t=1}^T d_i D_t(i).
\tag{26}
$$

We check that the sum of the left side of (25) over the last half of the run is at least $c' T^{1-\beta/2}$ with probability tending to one. Its expectation has this order by the first limit in (24), bounded second moments and $l'\Sigma l>0$. In each $Y_t$ in that half retain only the last $w=\lceil C T^\beta\log T\rceil$ innovations. The uniform deterministic truncation error is $O(T^{-4})$ by contraction with large enough $C$. Each truncated positive part has second moment $O(T^{-\beta})$. For pairs of terms at separation at most $2w$ use Cauchy–Schwarz. For larger separation their covariance is at most $C'\rho^{w-1}$ in absolute value by the Markov property and geometric mixing between the two windows. This applies to functions of rewards and transitions as well, by conditioning at the start of the later window and using uniform boundedness. The sum has variance $O(T\log T)$, which is $o(T^{2-\beta})$. This proves the claim.

The boundary term in (26) is $O(T^{\beta/2})$ in expected norm by (23). It follows from (25)–(26) that $\|\sum_{t=1}^T D_t\|$ is at least $c' T^{1-\beta/2}$ with probability tending to one. The linear sum is $O_{\Pr}(\sqrt T)$, and the sum of the true-to-nonlinear discrepancies is $O(T^{1-\beta})$ in expected norm. Thus the same lower order holds for the true error sum, with a smaller constant. The matching expectation upper bound is immediate from (23). This proves the second case and, since the two conclusions exclude each other, independence of the test result from the optimal selector.

### Same controlled system, different behavior

Take states $0,\ldots,L$ for an integer $L\ge1$ and two actions in each. At states below $L$ both actions go deterministically to the next state. At $L$ either action goes to zero or $L$ with equal probabilities. Rewards are zero except that the first action gives one at states $1,\ldots,L$. The only tie is at zero. There the two rows agree in both rewards and transitions. The optimal values at zero and $L$ differ. If the values at zero and $L$ were equal to $v$, the equation at $L$ would force $v=H$, impossible because the first reward at zero vanishes. Thus precisely the last two rows are noisy.

Any positive action probabilities give irreducibility and aperiodicity. Under fair action selection at zero the two masses there agree, so $I-\alpha A_0$ preserves equality of the two entries for every $\alpha$. The noisy coordinate vectors belong to that subspace and (21) holds. With unequal probabilities the masses differ. Applying fewer than $L$ powers of $A_0$ to the noisy vector for the first action at $L$ cannot yet reach state zero. At power $L$ the only contributions at zero are along the direct path. Their difference is
$$
(-\gamma)^L(d_{0,1}-d_{0,2})\prod_{j=1}^{L-1}d_{j,1}\ne0.
$$
Ordinary averaging then has the slower rate. In both cases the rows of $R_\pi$ for the two actions at zero coincide on all noisy columns. Every perturbation $BG$ leaves those actions tied in the restricted decision problem (17), so even the local Gaussian problem is linear. The transient effect in (21) matters independently of this static calculation.

## 8. Scope

The uniform impossibility concerns estimation, including unrestricted storage. It uses a sequence of gaps shrinking at fixed problem sizes. The streaming guarantees concern an estimator designed for a specified data length and do not assert a particular anytime cost. The two-action minimax calculation distinguishes the special family, the center-aware local problem, and learning throughout the unrestricted MDP class. In the latter class (4) leaves logarithmic questions outside the matching regime. The matrix test applies to the specified common-step average and a fixed exploratory chain. It gives no guarantee for arbitrary adaptive behavior, unbounded rewards, or changing step clocks. Formal coverage is recorded separately. These results are proposals for human review and carry no claim of priority.
