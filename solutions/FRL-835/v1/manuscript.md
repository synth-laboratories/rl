# Private experts at every horizon and every gap profile

A learner observes the entire loss vector after each decision. It can accumulate the losses in one block, pick a noisy leader and play that one action for the whole next block. How much does it lose if the entire sequence of decisions must be differentially private?

The smallest positive gap alone can give a very pessimistic answer. Here is one way to compute a sharper benchmark. Replace each loss by a coin flip of the same mean. For each possible sample size, draw a leader with probabilities proportional to the exponential of minus the private parameter times the loss counts. Sum the expected gaps and maximize over **one** common location of the means. This calculation need not itself be a private online algorithm.

We prove that this number determines the minimax pseudo-regret up to universal constants in the independent-action model. A single private strategy achieves it, with no knowledge of the gap profile or horizon. The result includes arbitrary ties, pure privacy parameters above one and horizons too short to separate the best two actions. We also give a simpler expression for the eventual cost with a unique best action, and analyze Laplace report-noisy-max without changing the length of the block used for selection.

## 1. Setting and relation to the open problem

There are $K\ge2$ actions. Each round the learner selects one, incurs its loss, and observes all losses in $[0,1]$. Vectors are independent and identically distributed across rounds. In the **product model** the coordinates are independent within the round, as in [Hu and Mehta, COLT 2024, p. 1](https://proceedings.mlr.press/v247/hu24a/hu24a.pdf#page=1). We state explicitly which results also hold in the **vector model** with arbitrary within-round dependence.

Write the sorted gaps as $0=\Delta_1\le\cdots\le\Delta_K=D\le1$. The means in label order are an unknown permutation of $p+\Delta_i$, with $0\le p\le1-D$. Let $\bar\Delta=K^{-1}\sum_i\Delta_i$. Pseudo-regret is the expected sum of the gaps of the selected actions. Pure $\varepsilon$-privacy, $\varepsilon>0$, refers to the distribution of the decision transcript on every fixed input. Changing one whole vector can increase the probability of any decision event by a factor of at most $e^\varepsilon$. We require this for every prefix, including when the inputs violate the stochastic assumptions. Regret concerns the stochastic experiment.

For a fixed gap vector and horizon $T\ge1$, let $V_T$ be the infimum over private strategies of the worst expected pseudo-regret over all product laws just described, including all permutations and all admissible $p$. The infimum can even know the sorted vector and horizon. The only private outputs here are actions. Write $V_T^{\rm vec}$ for the analogous quantity in the vector model.

**Prior results.** [Hu and Mehta](https://proceedings.mlr.press/v247/hu24a.html) ask for the optimal gap-dependent rate. [Wu and Wang](https://arxiv.org/pdf/2502.10997v2#page=8) give improved bounds, including a horizon-free result and a sharp deterministic rate with Gumbel perturbations. We discuss the exponential variant's scale separately in §11. [Cesari and Colomboni, May 2026](https://arxiv.org/pdf/2605.29148v1#page=1) already settle the worst-case minimum-gap question. With a unique best action, $\delta=\Delta_2>0$, they obtain $O(\log K/\delta+\log K/\varepsilon)$ by applying the exponential mechanism to a random prefix of a preceding block. Their proof covers the vector model. This answers that part of [FRL-835](../../../questions/FRL-835/v1/). In particular, the logarithm of the horizon in an older upper bound is not evidence of an actual loss of that order.

Here the gaps can be specified **individually**. The distinction is important even for equal gaps. If every suboptimal gap is one, losses are deterministic, a single vector identifies the optimum without privacy, and a nonprivate $\log K$ lower bound at that profile is false. The usual minimum-gap statement is a worst-case statement with a nondegenerate hard regime. Our finite-horizon benchmark distinguishes these regimes automatically.

## 2. Results

For $n\ge0$, take independent counts $C_i\sim{\rm Bin}(n,p+\Delta_i)$ and set
$$
r_n(\lambda,p)=
\mathbb E\frac{\sum_i \Delta_i e^{-\lambda C_i}}{\sum_i e^{-\lambda C_i}},
\qquad
B_T=\max_{0\le p\le 1-D}\ \sum_{n=0}^{T-1} r_n(\varepsilon,p).
\tag{1}
$$
In particular $r_0=\bar\Delta$. Use the uniform law on the minimizers for $\lambda=\infty$. The finite sum in (1) is a polynomial in $p$ of degree at most $K(T-1)$, with coefficients determined by the gaps and $\varepsilon$. It is an explicit one-dimensional optimization with no learners or private decision rules left in the formula. Exact evaluation by expanding all count vectors can be expensive.

**Theorem 1 (every product profile).** There is a universal constant $C$ such that
$$
B_T\ \le\ V_T\ \le\ {\rm Reg}_T({\cal A})\ \le\ C B_T .
\tag{2}
$$
Here the regret in the middle denotes worst-case regret for the profile. The same strategy $\mathcal A$ works simultaneously for all $K,T,\varepsilon,\Delta$ given only $K,\varepsilon$. Both optimum and strategy have zero regret when all gaps vanish. All constants in this paper may be taken independent of the parameters. The constants in the sample comparisons are conservative.

**Strategy $\mathcal A$.** Use successive blocks of lengths $1,2,4,8,\ldots$, truncating the last if necessary. Play uniformly at the first round. At each observation independently convert each coordinate $x$ to a Bernoulli draw of mean $x$. At the end of a complete block of length $N$, use the **whole block** of converted counts $s_i$ to draw one action with weights $e^{-\varepsilon s_i/2}$. Play that action for the next block. This is the Bernoulli-resampled Gumbel version of [Wu and Wang, Algorithm 1](https://arxiv.org/pdf/2502.10997v2#page=3). We analyze its finite-horizon profile optimality. No prefix randomization is needed.

For fixed conversion coins, neighboring inputs change each score by at most one. The unnormalized weight ratio and inverse normalizer ratio each cost at most $e^{\varepsilon/2}$, so the draw is private. One input vector affects only one draw. Disjoint blocks, independent coins and repetition of previous decisions therefore give transcript privacy, also after averaging conversion coins. On product data the converted counts have exactly the law in (1).

**Theorem 2 (eventual cost).** For $\Delta_2>0$, put
$$
m=\min\{1/4,1-D\},\qquad
L_i=1+\log\frac1{1-\Delta_i},\qquad
H=\max_{2\le i\le K}\frac{\log i}{L_i}.
$$
Use $L_i=\infty$ at $\Delta_i=1$. Then
$$
\sup_T V_T\ \asymp\ \sup_T V_T^{\rm vec}\ \asymp\
1+\frac{\log K}{\varepsilon}+H+
m\sum_{i=2}^K\frac1{i\Delta_i}.
\tag{3}
$$
The upper bounds hold for anytime strategies. The lower bounds hold on product laws. Equation (3) is a horizon-free bound and a matching large-horizon statement. It need not be a finite-horizon lower bound. Use (1) for that purpose in the product model.

For $D\le3/4$, the expression simplifies to $\log K/\varepsilon+\sum_{i=2}^K1/(i\Delta_i)$ up to constants. One close competitor at gap $d$ and all others at a constant gap then cost order $1/d+\log K+\log K/\varepsilon$. Putting all competitors at $d$ instead costs order $\log K/d+\log K/\varepsilon$. For the doubling construction with $h$ groups of $h$ actions at gaps $2^j d$, $0\le j<h$, the statistical sum without $m$ is of order $\log(1+h)/d$. This follows from the first group and the harmonic sum over all $K=1+h^2$ ranks. If $D=1$, (3) gives order $1+H+\log K/\varepsilon$ even when $d$ is tiny. There is no freedom to move the best mean away from zero in that case.

**Theorem 3 (full-block perturbations).** Even without Bernoulli conversion, Laplace report-noisy-max at scale $2/\varepsilon$ on each complete block achieves
$$
O\left(\bar\Delta+\frac{\log K}{\varepsilon}+
\min\left\{\sqrt{T\log K},\ \sum_{i=2}^K\frac1{i\Delta_i}\right\}\right)
\tag{4}
$$
in the vector model, where the rank sum is treated as infinite if $\Delta_2=0$. The bound may always be capped by $T$. This gives the optimal worst-case minimum-gap order for the original block schedule and noise family. The factor two in the scale matters for the stated adjacency. Section 10 gives the exact privacy calculation and a failure of a natural uniform-balancing interpretation of the open problem.

**Theorem 4 (three noise laws).** In Theorem 1 one can also select the largest perturbed negative count with iid Laplace or positive exponential noise at scale $2/\varepsilon$. With Bernoulli conversion, each of the three noise laws gives the same optimal order on every product profile. Without conversion, each has profiles on which its competitive ratio grows at least as $\log K$.

We prove Theorem 1 in §§3–7, Theorem 2 in §§8–9, Theorem 3 in §10 and Theorem 4 in §11.

## 3. Lower bound by swapping counts

Take Bernoulli product data at a fixed location $p$, with a uniformly random assignment of the sorted ranks to labels. Fix a round after $n$ observations. The distribution of that decision is a private function of the $n$ observations. Indeed future inputs can be fixed arbitrarily and intermediate decisions integrated out. Average over a relabeling of the arms and undo the relabeling on output. This preserves privacy and the Bayes risk. It suffices to consider a permutation-equivariant rule.

Given the count vector $s$, each column is a uniform binary string with its prescribed number of ones, independently of other columns. This conditional law is independent of the hidden permutation. On count vectors of prior probability zero we still use the same uniform strings. Let $v_i(s)$ be the rule's probability of choosing $i$ averaged over these strings. Let $b_i(s)$ be the posterior expected gap on positive-mass counts.

Two orderings give the lower bound.

1. If $s_i\le s_j$, then $b_i(s)\le b_j(s)$. Pair each assignment with the assignment that exchanges these labels. The likelihood is at least as high for the smaller mean on the smaller count, by the monotone likelihood ratio of binomial counts. Explicitly the ratio for interior means $u\le v$ is $[v(1-u)/(u(1-v))]^{s_j-s_i}$. The cross-multiplied inequality extends to endpoints. This also proves that minimum count is Bayes optimal without privacy.
2. If $s_i\le s_j$ and $d=s_j-s_i$, then
$$
v_i(s)\le e^{\varepsilon d}v_j(s).
\tag{5}
$$
Couple the input conditional on $s$ with the input conditional on swapped counts. In columns $i,j$, change a uniform choice of $d$ rows of type $(0,1)$ to $(1,0)$. There are enough such rows. The intersection size of the columns' one-sets is unchanged, and its distribution is symmetric in the two counts. Conditional on this size, row-permutation invariance gives the uniform law on the new pair. Other columns are untouched and independent. The coupled tables differ in $d$ rows. Iterating privacy and using equivariance proves (5).

Write $w_i=e^{-\varepsilon s_i}/\sum_j e^{-\varepsilon s_j}$. In increasing count order $v_i/w_i$ is nondecreasing by (5), as is $b_i$. Their covariance under $w$ is nonnegative. In general the covariance of two lists $f,g$ under weights $w$ equals $\tfrac12\sum_{i,j}w_iw_j(f_i-f_j)(g_i-g_j)$. Thus
$$
\sum_i b_i w_i\le\sum_i b_i v_i .
$$
Average over counts, sum over rounds under the **same** prior, and then maximize in $p$. This proves the lower bound in (2). Charging the private parameter afresh in this lower bound is valid because each marginal decision has that guarantee. The upper bound will only release one draw per disjoint block. The two temperatures $\varepsilon$ and $\varepsilon/2$ have different roles.

As another consequence, for $\lambda\le\varepsilon$ the fixed-count Gibbs rule at temperature parameter $\lambda$ has Bayes risk at least as large as the one at $\varepsilon$. No monotonicity in sample size will be needed.

## 4. Small privacy parameters

Suppose $0<\varepsilon\le1$ and $0\le n\le N/32$. On $N$ records, take a uniform subset of $n$ without replacement and draw with the larger parameter $\varepsilon$ on that subset. This auxiliary rule is $\varepsilon/2$-private on the $N$ records.

To check the constants, before subsampling the draw is $2\varepsilon$-private. A changed record is included with probability $q=n/N$. Conditional on its exclusion, write $a$ for the probability of an event, and conditional on inclusion write $b,b'$ for the two probabilities on neighboring inputs. One can couple exclusion with inclusion by replacing one uniformly chosen record of the excluding sample with the changed record. Thus $b\le e^{2\varepsilon}a$ as well as $b\le e^{2\varepsilon} b'$. It follows that
$$
(1-q)a+qb \le (1+q(e^{2\varepsilon}-1))((1-q)a+qb').
$$
Indeed $b-b'\le(e^{2\varepsilon}-1)\min(a,b')$ follows by considering $b'\ge a$ and $b'<a$ separately. The same proof applies in reverse. For $n=0$ the rule is constant in the data. This is the standard subsampling amplification argument, see [Balle, Barthe and Gaboardi](https://arxiv.org/abs/1807.01647). Convexity gives $e^{2\varepsilon}-1\le(e^2-1)\varepsilon$ while $e^{\varepsilon/2}-1\ge\varepsilon/2$, which suffices.

Apply §3 to this auxiliary rule with sample size $N$ and private parameter $\varepsilon/2$. Its product-law risk is exactly $r_n(\varepsilon,p)$ by exchangeability. Hence
$$
r_N(\varepsilon/2,p)\le r_n(\varepsilon,p).
\tag{6}
$$
This is a comparison of risks. The online procedure uses $N$ observations.

## 5. Large privacy parameters when the best mean is bounded away from one

Suppose $\varepsilon\ge1$, $D\ge1/4$ and thus $p\le3/4$. We show, for $N\ge256 n$ and $N\ge1$, that
$$
r_N(\varepsilon/2,p)\le C_0 r_n(\varepsilon,p)+C_0 e^{-c_0 N}\bar\Delta
\tag{7}
$$
for universal positive $C_0,c_0$. Amplification alone would lose a factor exponential in $\varepsilon$.

Condition on $N$ counts $s$ as in §3. Write $w$ for the Gibbs probabilities at $\varepsilon/2$ on these counts, and $v$ for the probabilities obtained by selecting on a uniform $n$-row subset at parameter $\varepsilon$. In the latter calculation the column subcounts are independent hypergeometric variables given $s$, because their conditional laws for any particular subset are identical products. We prove the comparison
$$
s_i\le s_j,\qquad s_i\le 7N/8
\quad\Longrightarrow\quad
v_i w_j\le w_i v_j .
\tag{8}
$$

If $s_j-s_i\ge2n$, the inequality follows because even conditional on the subset counts the ratio of the auxiliary probabilities is at most $e^{\varepsilon n}$. Otherwise start column $j$ with count $s_i$, and increase it to $s_j$ one at a time, leaving the other counts fixed. Initially $v_i=v_j$. At any intermediate step $v_i\ge v_j$, since raising $j$'s loss can only decrease its probability and increase that of $i$.

At current count $k$ choose one zero uniformly in column $j$ and flip it. This produces the next uniform column. Even conditional on the table and chosen subset, the probability of changing a sampled bit is at most $n/(N-k)\le 1/8$ by the numerical hypotheses. When a sampled bit changes, other probabilities increase by a total of at most the previous probability of $j$. Therefore the new $v_i$ is at most $v_i+v_j/8\le(9/8)v_i$ and the new $v_j$ is at least $(7/8)v_j$. The ratio grows by at most $9/7\le e^{\varepsilon/2}$. This proves (8).

Put $H_s=\{i:s_i>7N/8\}$. For any initial segment of the count ordering ending before $H_s$, summing (8) over pairs across the cut shows its $w$-mass is at least its $v$-mass. In particular $w(H_s)\le v(H_s)$. With $b_i$ the posterior expected gaps,
$$
\sum_i w_i b_i\ \le\ \sum_i v_i b_i+\sum_{i\in H_s} w_i b_i .
\tag{9}
$$
To see this, truncate $b$ to its last value before $H_s$ on the upper tail and use the initial segment inequalities for the truncated increasing list. If all indices are in $H_s$, just use nonnegativity.

We need an error proportional to $\bar\Delta$, which can be much smaller than one. For the following estimates fix any assignment of means to labels, and denote the resulting gaps by $\delta_i$. Averaging over counts and the prior permits replacing $b_i$ by $\delta_i$ inside the expectations in (9).

* If at least $K/2$ means are at most $13/16$, then except with probability at most $C e^{-c NK}$ at least $K/108$ counts are at most $27N/32$. Indeed each of those low means has probability at most $e^{-cN}$ of exceeding this threshold by Hoeffding's inequality. Use independence and a union bound over subsets of size at least $K/4$ when $N$ is sufficiently large. For smaller $N$ use the following refinement to avoid any loss in $K$. By Markov's inequality each of those means has probability at least $1/27$ of having count at most $27N/32$. Thus for all $N$ we can use the threshold of **$K/108$** such counts with failure probability $C e^{-c NK}$, by a binomial lower-tail bound for the bounded range of $N$. With $K/108$ such counts, every index in $H_s$ has $w_i\le108e^{-N/64}/K$. On the exceptional event bound the loss by $D\le K\bar\Delta$. Since $K e^{-c NK}\le C'e^{-c'N}$ for $N\ge1$, this proves the desired error bound in this case.
* Otherwise $\bar\Delta\ge1/32$, because more than half the means exceed $13/16$ and $p\le3/4$. Charge the upper-tail term to $v(H_s)$. Under $v$ the mass on means above $13/16$ is at most 16 times its conditional average true gap for the fixed assignment. For a lower mean, $v_i(s)$ is nonincreasing in its own count, by the uniform-flip coupling. The counts are independent across columns given the assignment. Hence $\mathbb E[v_i(s)\mathbf1_{s_i>7N/8}]\le\mathbb E[v_i(s)]\Pr(s_i>7N/8)$ by the opposite-order covariance inequality. The last probability is at most $e^{-cN}$. Summing gives at most $e^{-cN}$ in addition to the charged regret.

This proves (7). No assumption of uniform selection among statistically unresolved actions entered the argument.

## 6. A comparison of binomial order statistics

The remaining case is $\varepsilon\ge1$ and $D\le1/4$. We cannot just discard unusually high counts. All loss means may be very close to one. We prove
$$
r_N(\varepsilon/2,p)\le r_n(\infty,1/4)
\quad\text{for all admissible }p,\quad N\ge C_1 n,\quad N\ge1.
\tag{10}
$$
The comparison on the right uses the **same gaps** and interior means. The constant $C_1$ is universal. The proof is by coupling order statistics. Its two score distributions have quite different tails.

### A quantile slope bound

Let $S\sim{\rm Bin}(N,v)$ with $0<v<1$. Add independent noise $W=\lambda^{-1}\log E$ with $E$ a mean-one exponential random variable and $\lambda\ge1/2$. The minimum of independent scores $s_i+W_i$ chooses a label with probabilities proportional to $e^{-\lambda s_i}$, by the exponential race. Let $G(v,t)=\Pr(S+W\le t)$.

We claim that, writing $z=\min\{G,1-G\}$ at the point in question,
$$
-\partial_v G(v,t)\ \ge\
c z\min\{N,\sqrt{N\log(1/z)}\}.
\tag{11}
$$
This is uniform in $v,t,\lambda$ for $N\ge1$. Here and in this section derivatives hold thresholds fixed.

To handle both tails consider a lower-tail probability $F(v)=\mathbb E a_S$ at a fixed threshold, where $a_k=\Pr(W\le t-k)$. For the upper tail replace $S$ by $N-S$, $v$ by $1-v$, $W$ by $-W$ and $t$ by $N-t$. Both arrays, extended to every integer, have the following properties.

* They are positive, decreasing and log-concave.
* Whenever $a_k\le9/10$, both $a_{k-1}-a_k$ and $a_k-a_{k+1}$ are at least $\kappa a_k$ for an absolute $\kappa>0$.

For $W$ the values are $1-\exp(-\exp(\lambda(t-k)))$. Log-concavity follows since the derivative of $\log(1-\exp(-e^s))$ is $e^s/(\exp(e^s)-1)$, a decreasing function. For the reflected noise the values are $\exp(-\exp(-\lambda(t-k)))$, with concave logarithm. To check the second property put $r=e^\lambda\ge e^{1/2}$. The two neighbors of a value $a$ are $1-(1-a)^r,1-(1-a)^{1/r}$ for the first array and $a^{1/r},a^r$ for the second. The relative differences are smallest in $r$ at $e^{1/2}$ and have a strictly positive infimum on $0<a\le9/10$, by continuity and their limits at zero.

Suppose $F(v)=z\le1/2$. Define $h(v)=-F'(v)/(N F(v))$. Differentiating the binomial polynomial gives
$$
h(v)=\frac{\mathbb E[a_Y-a_{Y+1}]}{F(v)},\qquad
Y\sim{\rm Bin}(N-1,v).
\tag{12}
$$
This function is nondecreasing. To prove it write $r_k=1-a_{k+1}/a_k$, nonnegative and nondecreasing. The ratio in (12) is the average of $r_k/(1-vr_k)$ under probabilities proportional to
$$
\Pr(Y=k)a_k(1-vr_k).
$$
For $0<v<v'<1$ the likelihood ratio of the latter probabilities at $v'$ versus $v$ is nondecreasing in $k$. For one increment in $k$ the binomial likelihood ratio gains the factor $v'(1-v)/(v(1-v'))$, and the ratio $(1-v'r_k)/(1-vr_k)$ stays between $(1-v')/(1-v)$ and one. The product of the gain and the worst possible loss is at least one. Monotonicity of the average follows by the covariance argument of §3 and monotonicity of $r_k/(1-vr_k)$ in both arguments.

Put $h=h(v)$ and give $S$ its conditional law $Q$ weighted by $a_S/F(v)$. The binomial score identity gives
$$
Nv-\mathbb E_Q S = Nv(1-v)h .
\tag{13}
$$
If $h\ge\kappa/2$, (11) follows. Otherwise $Q(a_S>9/10)>1/2$. Indeed remove one uniformly chosen trial to produce $Y$ from $S$ under the original law. Given $S=k$, the numerator's integrand in (12) is either $a_{k-1}-a_k$ or $a_k-a_{k+1}$. Both are at least $\kappa a_k$ on $a_k\le9/10$.

Let $k_0$ be the largest $k\in\{0,\ldots,N\}$ with $a_k>9/10$. Since the conditional tilt is decreasing,
$$
\mathbb E_Q(S-Nv)_+\le\mathbb E(S-Nv)_+\le\sqrt N.
$$
By (13) and $Q(S\le k_0)>1/2$ we get
$$
Nv-k_0\le 2Nh+2\sqrt N .
$$
Set $v'=\max(0,v-2h-5/\sqrt N)$. If $v'=0$ then $F(v')=a_0>9/10$. Otherwise $k_0-Nv'\ge3\sqrt N$, so Chebyshev with variance at most $N/4$ gives $F(v')\ge (9/10)(35/36)>4/5$. Integrating the nondecreasing $h$ from $v'$ to $v$ yields
$$
\log((4/5)/z)\le Nh(v-v')\le 2Nh^2+5\sqrt N h .
$$
The left side is at least $\log(8/5)$, so $\sqrt N h$ is bounded below by a positive constant. The right side is then $O(Nh^2)$ and $\log(1/z)=O(Nh^2)$. This proves (11), including both tails by reflection.

### Transport between two experiments

For the reference experiment let $A(u,t)$ be the CDF of $\operatorname{Bin}(n,u)+U$ with $U$ independent uniform on $[0,1]$ and $1/4\le u\le1/2$. This jitter only breaks ties. At $z=\min(A,1-A)>0$,
$$
-\partial_u A(u,t)\le C z\min\{n,\sqrt{n\log(1/z)}\}.
\tag{14}
$$
Indeed conditioning on the rarer event, the derivative in absolute value divided by $z$ is the absolute conditional mean shift of the count divided by $u(1-u)$. That shift is at most $n$ and also at most $\sqrt{(n/2)\log(1/z)}$. The latter follows by Jensen applied to either sign of the centered count with exponent $s>0$, using the binomial moment bound $e^{ns^2/8}$ and dividing by the probability $z$, then minimizing in $s$. At the extreme thresholds where $A\in\{0,1\}$ no derivative bound is required.

Couple each action using the same independent uniform quantile in the two experiments. Write $d$ for a gap. At any fixed reference score $t\in(0,n+1)$ the unique number $b(d)$ satisfying
$$
G(p+d,b(d))=A(1/4+d,t)
$$
is nondecreasing in $d\in[0,D]$. Indeed the density on the left is strictly positive. For $p+d$ interior, implicit differentiation gives the derivative sign of $\partial_u A-\partial_v G$, nonnegative by (11) and (14) once $N\ge C_1 n$ for a sufficiently large universal $C_1$. Both sides use the same tail probability $z$. Continuity extends this to endpoints. The argument for $n=0$ uses the constant-in-$u$ reference CDF.

Take a pair with ordered gaps $d_i<d_j$. If $i$ beats $j$ in the reference experiment, set $t$ to $i$'s realized reference score. The transported score of $i$ is $b(d_i)$, while that of $j$ exceeds $b(d_j)\ge b(d_i)$. Thus a more expensive winner cannot replace the reference winner. Scores are almost surely distinct. Taking expectations with $\lambda=\varepsilon/2$ proves (10). The coupling also orders every increasing function of the selected gap in this comparison.

## 7. From one block to a transcript

For each profile and location choose a reference location $p_0=p$ in §§4–5 and $p_0=1/4$ in §6. It does not change with time. By (6), (7), (10) and nonprivate Bayes optimality, for one universal integer power of two $M\ge256$ and any $0\le n\le N/M$,
$$
r_N(\varepsilon/2,p)\le C r_n(\varepsilon,p_0)+C e^{-cN}\bar\Delta .
\tag{15}
$$
Play in the block after $N$ contributes at most $2N$ times the left side. For dyadic $N<2M$ use $n=0$, paying $O(M\bar\Delta)$. Thereafter average over $N/(2M)<n\le N/M$. These sets of integers are disjoint, have size $N/(2M)$ and lie in $\{1,\ldots,T-1\}$ whenever such a block starts before the horizon ends. The exponential remainder sums to $O(\bar\Delta)$. Since (1) includes $r_0=\bar\Delta$, (2) follows.

In particular (1) can be used at short horizons without replacing the actual collection of near-optimal actions by a single worst gap. The strategy knows neither the reference location nor which of the three comparisons proves its guarantee. In the small-privacy regime the argument up to (6) and the block summation apply also to any nonnegative nondecreasing loss of the selected gap, including any tail indicator, by using its posterior expectation in §3.

## 8. Lower bounds at a fixed gap vector

Assume $\Delta_2>0$. We give separate lower bounds for the four terms in (3). Different locations of the means are allowed in separate lower bounds because the maximum dominates their average. Each location is fixed across time within its own proof. All examples have independent Bernoulli coordinates and a uniform random assignment to labels. Indices below denote ranks unless specified otherwise.

### The privacy cost

Use $p=0$. Let $C_i(t)$ be the counts after $t$ observations and $Z_t=\sum_i e^{-\varepsilon C_i(t)}$. For the next observation $X$, Jensen yields
$$
\log Z_t-\log Z_{t+1}\le
\varepsilon\frac{\sum_i e^{-\varepsilon C_i(t)} X_i}{Z_t}.
$$
In expectation the quotient is $r_t(\varepsilon,0)$. We have $Z_0=K$, and $Z_t\to1$ almost surely since every nonoptimal count diverges. Bounded convergence and (1) give the lower bound $\log K/\varepsilon$ for $\sup_T V_T$. A finite-horizon version follows by Jensen in $\mathbb E\log Z_T$,
$$
V_T\ge\frac1\varepsilon\log
\frac{K}{\sum_i[1-(1-e^{-\varepsilon})\Delta_i]^T}.
\tag{16}
$$
For deterministic product data the same count-order reasoning on Bernoulli observations need not apply. The Bernoulli instance here is stochastic except at boundary means.

### The saturation term and the constant

Still use $p=0$ and give up privacy in the lower bound. A minimum count is Bayes optimal and the best action always has zero count. Define $q_i(t)=(1-\Delta_i)^t$ with $q_i(0)=1$ and $A_t=\sum_i q_i(t)\ge1$. The risk of uniform tie breaking among the zero counts is at least
$$
\frac{\sum_i \Delta_i q_i(t)}{1+A_t}
\ \ge\ \frac{\sum_i\Delta_i q_i(t)}{2 A_t}.
\tag{17}
$$
Indeed an action has count zero with probability $q_i(t)$. Given this event the expected number of zero counts is at most $1+A_t$ by independence. Use convexity of the reciprocal.

Let $J$ be the number of gaps at most $7/8$, including the optimum. Removing indices above $J$ can only decrease the weighted average on the right of (17). For $A'_t=\sum_{i\le J}q_i(t)$ the restricted average equals $1-A'_{t+1}/A'_t$ and $A'_{t+1}/A'_t\ge1/8$. Thus summing (17) gives at least a constant times $\log J$ by telescoping $\log A'_t$. If $J=1$, the first round alone costs at least $7/16$. These arguments give $1+\log J$ up to constants.

Take any $i>4J^2$ with $\Delta_i<1$. At every integer $0\le t\le(\log i)/(4 L_i)$ each rank from $J+1$ through $i$ has zero-count probability at least $i^{-1/4}$. Their sum is at least $(i-J)i^{-1/4}$, at least a constant times $J$. All ranks above $J$ have gap above $7/8$, so (17) gives a constant per such round. This proves the lower bound $\log i/L_i$. The remaining ranks contribute at most $O(1+\log J)$ to the maximum defining $H$.

### The statistical sum

If $m=0$ this term vanishes. Otherwise use $p=m$. For $d=m 16^{-\ell}$, $\ell=0,1,\ldots$, write $j=j_\ell=\#\{i:\Delta_i\le d\}$ and $k=j_{\ell+1}$. Call the scale useful when $j\ge2$ and $k\le j^{1/4}$. On each useful scale, for all
$$
0\le t\le\frac{m\log j}{128 d^2}
\tag{18}
$$
the probability of selecting a gap above $d/16$ after $t$ observations is bounded below by a positive constant.

To see this, fix a rank $i\le j$. In a reference experiment exchange its label assignment with a uniformly chosen rank among the first $j$, then generate the observations. For purposes of the test the target label is still the label assigned to $i$ **before** the exchange. Conditional on the post-exchange permutation the target is uniform among the first $j$ labels. The decision rule therefore selects it with probability at most $1/j$ in the reference experiment. Include the original permutation and random exchange choice in the joint probability space under both experiments, hidden from the learner. In the actual experiment observations use the original assignment. Each of the two affected Bernoulli means is in $[m,2m]\subset(0,1/2]$. Against a Bernoulli mean $v$, the likelihood ratio for mean $u$ has second moment
$$
1+(u-v)^2/[v(1-v)]\le 1+2d^2/m .
$$
Independence gives a second moment at most $\exp(4td^2/m)$ for the joint likelihood ratio. Any other columns, including deterministic ones, have identical laws. Cauchy–Schwarz bounds the actual probability of selecting the target by $e^{2td^2/m}/\sqrt j$. Summing over the first $k$ ranks and using (18) gives at most $j^{-15/64}\le2^{-15/64}$. This proves the claim.

For any gap $x\ge0$, the sum of the geometric scales $d$ with $x>d/16$ is at most $256x/15$. We can therefore add the threshold lower bounds over useful scales and all their rounds, up to a constant, even though the ranges of times can intersect. Each scale contributes at least a constant times $m\log j_\ell/d$.

Write $a_\ell=m\log j_\ell/d$. At an unused scale with $j_\ell\ge2$ we have $a_\ell\le a_{\ell+1}/4$. Scales with $j_\ell=1$ contribute zero. Hence the sum over useful scales controls the whole finite nonzero sum of the $a_\ell$. Grouping the gaps in $(d/16,d]$ gives
$$
m\sum_{2\le i\le K:\,\Delta_i\le m}\frac1{i\Delta_i}
\le 16\sum_{\ell\ge0}\frac{m\log j_\ell}{m16^{-\ell}} .
$$
Here $\sum_{i=2}^j1/i\le\log j$. The ranks with $m<\Delta_i\le7/8$ add at most $\log J$. For the larger gaps the missing amount is at most $(8/7)m\log K$, which is $O(H)$ since $m L_K\le1$ when $D<1$. This completes the lower half of (3).

## 9. Matching upper bound for the eventual cost

We prove the upper bound in (3) even in the vector model. The following proof uses a second anytime strategy. It protects against a large number of almost deterministic bad actions. In this section the block totals $S_i$ are of the original losses. We write $N$ for the preceding block size, always dyadic, and can use the sorted labels when analyzing the rule.

Put $\rho=\varepsilon/4$, $\beta=\min(\rho,1/128)$ and $d_i=S_i-\min_j S_j$. Select in each block as in §2, now with weights
$$
\exp\{-\beta d_i-(\rho-\beta)(d_i-N/4)_+\}.
\tag{19}
$$
A record changes $d_i$ by at most two. The exponent as a function of $d_i$ is $\rho$-Lipschitz. Thus the same ratio calculation gives transcript privacy. The thresholds here are fixed constants and the strategy has no input describing the means or gaps.

As before $J$ counts gaps at most $7/8$. We will use $\log J=O(H)$ for $J\ge2$. Also, for $b>0$ and $A\ge1$,
$$
\sum_{N=1,2,4,\ldots} N\min(1,Ae^{-bN})\le C(1+\log A)/b .
\tag{20}
$$
This follows by comparison with twice the integral of the decreasing function on the intervals $[N/2,N]$. Each selected action is used at most $2N$ times.

### Removing large gaps

Use the following simultaneous events.

* For every $i\le J$, $|S_i/N-(p+\Delta_i)|\le1/64$.
* For every $i>J$, $S_i-S_1\ge 2N/3$.

The first failure probability is at most $2J e^{-cN}$. For the second, the averages of $1-X_i$ and $X_1$ have means at most $r=1-\Delta_i\le1/8$. A failure forces one to exceed $1/6$. For $r>0$ the Chernoff bound for $[0,1]$ variables gives probability at most $2\exp(-N\,\operatorname{kl}(1/6,r))$ using binary relative entropy. This follows by bounding the exponential moment by that of the endpoint Bernoulli variable. The ratio $\operatorname{kl}(1/6,r)/(1+\log(1/r))$ has positive infimum on this range, by continuity and its limit $1/6$ at zero. When $r=0$ the event cannot fail. Thus the second failure probability is at most $2\sum_{i>J} e^{-c N L_i}$. For $N\ge4H/c$ each summand is at most $e^{-cN/2}/i^2$. The failure contributions over all blocks cost $O(1+H+\log J)$ by (20) and the geometric sum of earlier block lengths.

On the events above, the empirical minimum occurs among the first $J$ actions. Each action of gap at most $1/8$ has $d_i\le 5N/32<N/4$. For $1/8<\Delta_i\le7/8$ we have $d_i\ge3N/32$, and for $i>J$ we have $d_i\ge2N/3$. The normalizer of (19) is at least one. The total selection probabilities of these last two groups are at most
$$
\min(1,J e^{-3\beta N/32}),\qquad \min(1,K e^{-5\rho N/12})
$$
respectively. Their cumulative costs are $O(1+\log J+(\log K)/\varepsilon)$ by (20).

It remains to estimate the gaps at most $1/8$. On the simultaneous events their weights are proportional to $e^{-\beta S_i}$. Restricting the denominator to these actions only increases each contribution, after which we can drop the events. We can do this again separately for either of two subsets of these actions containing the best action.

### A deterministic inequality for weighted gaps

Let $I$ be any set of indices including the best action and write
$$
Z_I(t)=\sum_{i\in I}e^{-t\Delta_i},\qquad
h_I(t)=\log Z_I(t/2)-\log Z_I(2t).
$$
Suppose a subprobability vector $w$ on $I$ satisfies, for some $a\ge0$ and $t>0$,
$$
w_i\le \frac{\exp(a-3t\Delta_i/4)}{Z_I(2t)} .
$$
Then
$$
t\sum_{i\in I}\Delta_i w_i\le C(h_I(t)+a).
\tag{21}
$$
For $h_I(t)+a\ge1$, the total weight with $t\Delta_i\ge z$ is at most $\min(1,e^{a+h_I(t)-z/4})$. Integrate in $z\ge0$. For $h_I(t)+a<1$, use
$$
x e^{-3x/4}\le4(e^{-x/2}-e^{-2x})\quad (x\ge0),
$$
by integrating $x e^{-u x}$ for $u$ from $1/2$ to $3/4$. This gives at most $4e^a(e^{h_I(t)}-1)$, of the desired order. In particular there is no constant charge for every block.

Since $Z_I(0)=|I|$ and $Z_I(t)\ge1$,
$$
\sum_{N=1,2,4,\ldots} h_I(\beta N)\le 2\log |I|
\tag{22}
$$
by telescoping. This same bound applies to any subcollection by nonnegativity.

### Gaps at least $m$

Take the set $I$ of remaining actions of gap at least $m$, including the optimum by convention. Only positive gaps need to be charged. If $m=0$ this includes every remaining action. Let $t=\beta N$, $z_i=e^{-2t\Delta_i}/Z_I(2t)$ and $\bar d=\sum_i z_i\Delta_i$ on this set. Let $H(z)=-\sum_i z_i\log z_i$. The usual weighted geometric-mean bound on the denominator gives each restricted empirical probability
$$
\frac{e^{-\beta S_i}}{\sum_{j\in I} e^{-\beta S_j}}
\le e^{-H(z)}\exp(-\beta(S_i-\sum_j z_j S_j)).
$$
For one vector $X$, the variable $Y=X_i-\sum_j z_j X_j$ is in $[-1,1]$, with mean $\Delta_i-\bar d$ and variance at most $2p+\Delta_i+\bar d\le8m+\Delta_i+\bar d$. Indeed $(x-y)^2\le x+y$ on the unit square and $p\le4m$. Using $e^x\le1+x+x^2$ for $|x|\le1$ on the centered, scaled variable gives
$$
\mathbb E e^{-\beta Y}
\le\exp(-\beta(\Delta_i-\bar d)+\beta^2(8m+\Delta_i+\bar d)).
$$
For $\Delta_i\ge m$, $\Delta_i>0$, the exponent is at most $-3\beta\Delta_i/4+2\beta\bar d$. Take products across observations and use $H(z)=\log Z_I(2t)+2t\bar d$. Thus the expected weights on positive gaps satisfy (21) with $a=0$, setting the entry of the optimum to zero in the subprobability vector. Equations (21)–(22) charge $O(\log |I|/\beta)$ overall for these actions.

### A deviation estimate for small gaps

We record the details because a separate worst-case charge at each scale can lose the profile dependence. Let $I$ be a prefix of the ordered actions with unique optimum, $0<\Delta_i\le v$ for its nonoptimal actions, $0<v\le1$, and $\operatorname{Var}(X_i-X_1)\le 9v$ for all its actions. For $a\in\{1/8,1/4\}$ define
$$
U_N=\max_{i\in I}
\left(\left|(S_i-S_1)/N-\Delta_i\right|-a\Delta_i\right)_+ .
$$
Then
$$
\sum_{\substack{N\ {\rm dyadic}\\N\ge\log(2|I|)/v}}
 N\mathbb E U_N
\le C v\sum_{2\le i\le |I|}\frac1{i\Delta_i}.
\tag{23}
$$
Singleton sets have zero on both sides.

For $d=v2^{-\ell}$, $\ell\ge0$, consider a nonempty group $(d/2,d]$ and let $k\ge2$ count all actions of $I$ with gap at most $d$. Put $b=\log(2k)$. Let $U_N(d)$ be the maximum restricted to the group. Bernstein's inequality and a union bound give
$$
\Pr(U_N(d)>x)\le
\min\{1,\exp(b-cN\min((x+d)^2/v,x+d))\},\qquad x\ge0.
\tag{24}
$$
This uses only independence across rounds and boundedness of the difference. Without the offset $d$, integrating the minimum of one and this tail gives $C(\sqrt{vb/N}+b/N)\le C'\sqrt{vb/N}$ in the range of (23). For example split at a large constant times $\sqrt{vb/N}+b/N$ and on the remaining interval absorb $b$ into half the exponent.

For $N\ge C_2 v b/d^2$ with $C_2$ sufficiently large, $\min((x+d)^2/v,x+d)$ dominates half the sum of $d^2/v$ and $\min(x^2/v,x)$. Absorb $b$ into the first part of the exponent and integrate to obtain $C\sqrt{v/N}\exp(-c'N d^2/v)$, using $N\ge1/v$ for the exponential tail integral. Multiplying by $N$ and summing the earlier dyadic range gives $O(v b/d)$, by the sum of a geometric progression. The later sum is $O(v/d)$, by summing $\sqrt z e^{-c'z}$ over doubling values of $z=N d^2/v$.

Finally $b\le C\sum_{i=2}^k1/i$. For each rank $i$ the reciprocals $1/d$ over $d\ge\Delta_i$ sum to at most $2/\Delta_i$. Summation proves (23).

### Completing the vector upper bound

Take $I$ to contain the optimum and the remaining gaps strictly below $m$, so $v=m$ and the variance condition follows from $2p+\Delta_i\le9m$. If no such positive gap remains, skip this step. Blocks with $N<\log(2|I|)/m$ cost $O(\log(2|I|))$ by bounding each gap by $m$. Otherwise put $a=1/4$ in (23). For $t=\beta N$ the restricted Gibbs probabilities obey pointwise
$$
\frac{e^{-\beta(S_i-S_1)}}{\sum_{j\in I}e^{-\beta(S_j-S_1)}}
\le\frac{e^{2tU_N-3t\Delta_i/4}}{Z_I(2t)} .
$$
Indeed the denominator is at least $e^{-tU_N}Z_I(2t)$ by the other direction of the deviation inequality. Apply (21) with the offset $2tU_N$, multiply by $2/\beta$ for the next block, and sum. Equations (22)–(23) give
$$
O\left(\frac{\log |I|}{\beta}+m\sum_{i=2}^{|I|}\frac1{i\Delta_i}\right).
$$
Since $|I|\le J$ and $1/\beta\le128+4/\varepsilon$, all costs including the first round fit (3).

## 10. What happens with Laplace perturbations?

### Privacy of a noisy leader

Use independent noises $\xi_i$ with density $e^{-|x|/b}/(2b)$. Select a maximizer of $\xi_i-S_i$, now using **raw** losses. Conditional on all rival noises, a given action wins by exceeding a threshold that changes by at most two on replacing a whole vector. Translating the Laplace density by two changes it by a factor at most $e^{2/b}$. This proves $2/b$-privacy for each choice and thus for the transcript by the same disjointness as in §2.

The constant is exact as a supremum over allowed instances and block lengths. For $K=2$ and $S_1-S_2=x\ge0$, the chance the first action wins is
$$
P_b(x)=\Pr(\xi_1-\xi_2\ge x)=\tfrac14(2+x/b)e^{-x/b}.
\tag{25}
$$
Indeed integrate the Laplace survival function at $x+y$ against the density at $y$, splitting at $-x$ and zero. Take a dyadic $N\ge x+2$, realize the difference $x+1$ on the first $N-1$ rows, then replace the last row $(0,1)$ by $(1,0)$. The event of playing action one in the next block has probability ratio
$$
P_b(x)/P_b(x+2)=e^{2/b}\frac{2+x/b}{2+(x+2)/b}\ \longrightarrow\ e^{2/b}.
$$
Thus scale $1/\varepsilon$ fails the stated whole-vector privacy condition on some finite horizons, even for two actions. The same example works in gain notation by complementing losses. This affects [Hu et al., Algorithm 4, Theorem 8 and Appendix D.1, v3](https://arxiv.org/pdf/2102.07929v3#page=15), where the final inequality (50) invokes report-noisy-max, and the scale in [Hu and Mehta, p. 2](https://proceedings.mlr.press/v247/hu24a/hu24a.pdf#page=2). We use $b=2/\varepsilon$ as in [Wu and Wang, Algorithm 1](https://arxiv.org/pdf/2502.10997v2#page=3). The first action is uniform independently of the data. A fixed first action costs at most one instead.

### A potential on the true means

Use any centered integrable noise vector independent of the losses whose law is the same at every block size. Put
$$
f(t)=\max_i(\xi_i-t\Delta_i).
$$
This is nonincreasing and bounded below by $\xi_1$. Evaluate the following comparison on the noise vector used for selection. Write $J_N$ for the winning label, and use $U_N$ of §9 for **all** actions with $a=1/8$, allowing ties among true means in its definition. The selected empirical score relative to the unperturbed best count $S_1$ gives
$$
\xi_{J_N}-\tfrac78 N\Delta_{J_N}
\ \ge\ f(9N/8)-2NU_N .
$$
Indeed subtracting $S_i-S_1$ from a noise coordinate puts it between $\xi_i-9N\Delta_i/8-NU_N$ and $\xi_i-7N\Delta_i/8+NU_N$. Comparing with $f(N/2)$ yields
$$
\tfrac38 N\Delta_{J_N}\le f(N/2)-f(2N)+2NU_N.
\tag{26}
$$
Taking expectations and summing over dyadic $N$ makes the first differences telescope to at most $2\mathbb E f(0)$. Only equal noise laws are needed for this expectation argument. The algorithm itself always uses fresh independent noise.

For Laplace perturbations $\mathbb E f(0)\le b(1+\log K)$ by integrating the union bound. Hoeffding's inequality gives $\mathbb E U_N\le C\sqrt{\log K/N}$ without using the offset. Thus the dyadic sum of $N\mathbb E U_N$ through $T$ costs $O(\sqrt{T\log K})$. If $\Delta_2>0$, (23) with $v=1$ bounds the sum on all later scales by the rank sum in (4). Earlier scales $N<\log(2K)$ cost $O(\log K)$ since $U_N\le2$, also covered by the rank sum. Use at most $2N$ plays per draw and add the first-round cost. This proves Theorem 3. Deterministic losses have $U_N=0$ and incur only the first-round and noise costs.

### The uniform hypothesis

[Hu and Mehta, pp. 3–4](https://proceedings.mlr.press/v247/hu24a/hu24a.pdf#page=4) suggest approximate balancing of mistakes across actions that have yet to be sufficiently sampled. They give an informal heuristic with a sampling scale $\log K/(\varepsilon\Delta_j)$ in the noise-dominated regime. We test constant-factor balancing on this scale. Both directions can fail, even arbitrarily far below the proposed thresholds for the compared actions.

Use $K=1+h^2$, with $h$ groups of $h$ actions at gaps $2^j d$, $0\le j<h$, $d=2^{-h}$. The largest gap is $D=1/2$. Set $\varepsilon=d^2$ and $b=2/\varepsilon$. For deterministic losses of these gaps above $p=1/4$, the comparison uses independent unit Laplace noises minus penalties $u2^j$ with $u=Nd/b$. It has the same conclusions for independent Bernoulli losses of the given means. Indeed through all dyadic $N\le C b\log K/d$, all errors $|S_i-N(p+\Delta_i)|/b$ are at most one except on an event of probability smaller than any power of $1/K$, by Hoeffding and a union bound. This uses $b^2/N\ge c/(d\log K)$, and there are only $O(h+\log\log K)$ block sizes here. Condition on the counts on this good event.

A useful bound is that a particular label with penalty $s\ge0$ has probability at most $C'e^{-s}/r+e^{-c'r}$ of winning against $r$ other labels with penalties at most one. Indeed for $M$ the maximum of their unit noises the target noise has to exceed $M+s-3$. The probability $M<0$ is $2^{-r}$, and $\mathbb E[e^{-M}\mathbf1_{M\ge0}]\le2/(r+1)$ since each noise evaluated in its own survival function is uniform and the expected minimum is $1/(r+1)$. The unit Laplace tail is bounded by $e^{-x}$ for every real threshold $x$.

* Choose a dyadic $N$ with $\sqrt{\log h}\le ND/b<2\sqrt{\log h}$. **All** groups have $N\varepsilon\Delta_j=o(\log K)$. The first half of the groups give $r\ge cK$ rivals with penalties at most one. The optimum wins with probability $O(1/K)$, while any particular last-group action wins with probability $o(1/K)$ even conditional on a mistake. Also, throughout the interval up to $N\le b\log K/D$, the same $r$ lower bounds apply. The total expected plays of the last group in the ensuing blocks are $O((h/K)b/D)$ by (20) with $A=1$, with negligible exceptional terms. This is a vanishing fraction of the $\Theta((h/K)b\log K/D)$ from uniform mistakes over that interval. The conclusion holds for any fixed positive multiple of this cutoff.
* Choose instead $1\le u<2$. There are at least $c\log\log h$ groups with $u2^j\le\sqrt{\log h}$, all arbitrarily far below the sampling scale in ratio. Yet the first group wins with probability bounded below by an absolute positive constant. For example take the score threshold $\log h+5$. A first-group noise exceeding $\log h+8$ suffices to clear it, which happens for at least one of the $h$ labels with probability bounded below. The probability that any outside label clears it is bounded above by
$$
\tfrac12 e^{-4}\left(h^{-1}+\sum_{j\ge1} e^{-2^j}\right)<1/2,
$$
by a union bound. The two events use disjoint noises. This gives the same positive lower bound conditional on a mistake, whereas uniform balancing among the unresolved actions would give the group vanishing mass.

Using $1/\varepsilon$ for $b$ gives the same balancing failures. These tests concern the proposed sampling scale and genuine comparability of expected mistakes. They leave room for other definitions of uncertainty or aggregate inequalities. Equation (26) explains how the total cost can stay small without uniformity.

### Why the profile result uses conversion

A final separation concerns **short horizons**. Let $K$ be even, $T=\lfloor(\log K)/10\rfloor$ and $\varepsilon=100\log K$. Use one optimal action, $K/2-1$ near actions of gap $T^{-2}$ and $K/2$ bad actions of gap $1/8$, for $K$ sufficiently large. In one product instance, the best and near actions have deterministic losses with $p=1/2$, and the bad actions are independent Bernoulli. In any completed block of size $1\le N\le T$, the probability that no bad action has count zero is at most $\exp(-(K/2)(3/8)^T)=o(1)$. With probability $1-o(1)$ all perturbations at scale $2/\varepsilon$ have magnitude below $1/8$. A bad action then beats all the deterministic ones. Thus raw Laplace selection has regret $\Omega(\log K)$ at this horizon.

On the other hand $V_T=\Theta(1)$ here. To bound (1) uniformly over $p\le7/8$, let $\mu$ denote the expected number of near actions with count zero at time $0\le n<T$. We have $\mu=(K/2-1)(1-p-T^{-2})^n\ge cK(1/9)^T$. Except with probability $e^{-c'\mu}$ there are at least $\mu/2$ such actions. The expected Gibbs mass on bad actions is bounded by
$$
e^{-c'\mu}+\frac K\mu\left((1-p-1/8)^n+e^{-\varepsilon}\right)
\ \le\ C e^{-c'' n}+o(T^{-1}),
$$
using the expected number of zero counts among bad actions and bounding each positive-count weight by $e^{-\varepsilon}$. Use the convention $0^0=1$. The near actions cost at most $1/T$ overall. Equation (2) now gives the upper bound, and the first round gives the lower bound. Consequently the raw full-block Laplace rule can have an unbounded competitive ratio on product profiles even though (4) settles its worst-case minimum-gap behavior. The conversion in §2 protects against this disparity of sampling variances.

## 11. Profile optimality for two further noise laws

We first record a spare margin in (15). The same bound holds with $3\varepsilon/8$ in place of $\varepsilon/2$ on the left, with possibly different universal constants. Here are the three checks.

* In §4, $(e^2-1)/32<3/8$.
* In §5, $9/7<1+3/8\le e^{3\varepsilon/8}$ when $\varepsilon\ge1$. For the far-count comparison in (8) use $s_j-s_i\ge 3n$. In the other case $n/(N-k)\le1/8$ still holds since $N/8-3n\ge29n$. For the high counts the exponential penalty becomes at least $3N/256$.
* In §6 the smaller bound on $\lambda$ is $3/8$. The proof of (11) applies verbatim with $e^{3/8}$ as the lower bound on the neighbor factor. This changes only absolute constants.

We now compare the perturbed winner to a Gibbs draw. Conditional on the converted counts $s_i$, set
$$
z_i=\exp\big(-(s_i-\min_j s_j)/b\big),\qquad
w_i(\alpha)=\frac{z_i^\alpha}{\sum_j z_j^\alpha},\qquad b=2/\varepsilon .
$$
Let $\nu_i$ be the probability of winning with scores $X_i+\log z_i$ for independent **unit** noises $X_i$. Write $g_i$ for the posterior expected gap of §3, sorted in increasing count order. For the product-law regret one may use the uniform permutation prior because all rules compared here are equivariant. After conditioning we therefore need to bound $\sum_i \nu_i g_i$. This use of the posterior is essential for the Laplace upper comparison. No common ordering between empirical counts and true gaps is assumed.

### Positive exponential noises

Write $Z=\sum_j z_j$. The maximum score is nonnegative almost surely because some $z_j=1$. Integrating over winning scores $t\ge0$, then substituting $u=e^{-t}$, gives
$$
\nu_i=z_i\int_0^1\prod_{j\ne i}(1-u z_j)\,du\le 2 w_i(1).
\tag{27}
$$
For $Z<2$ use the bound one for the integral. Otherwise integrate $\exp(-u(Z-z_i))$ and use $Z-z_i\ge Z/2$. Conversely over $[0,1/(2Z)]$ the product is at least $1-\sum_{j\ne i}u z_j\ge1/2$, so $\nu_i\ge w_i(1)/4$. The upper bound and (15) prove the regret claim.

The unit exponential survival is $\exp(-\max(0,t))$, so the conditional threshold proof of §10 gives privacy with this $b$. The sharp constant follows already from two actions. The difference has upper tail $\tfrac12 e^{-x/b}$ at $x\ge0$ in original units, by integrating $e^{-(x+y)/b}e^{-y/b}/b$ over $y\ge0$. Thus the replacement in §10 gives probability ratio $e^{2/b}$ exactly. Integer-valued inputs suffice, so conversion leaves this example unchanged. In particular the exponential scale $1/\varepsilon$ displayed in [Wu and Wang, v2, Theorem 2](https://arxiv.org/pdf/2502.10997v2#page=6) needs a factor two for whole-vector replacement. This does not change the order of their bounds upon rescaling. The Gumbel and Laplace scales $2/\varepsilon$ in that theorem have the required calibration.

### Laplace noises

Let $M=\max_i(X_i+\log z_i)$. If the unit noise has positive density $f$ and CDF $F$ on the line, the conditional winner probabilities given $M=t$ are proportional to
$$
R(t-\log z_i),\qquad R(x)=f(x)/F(x).
$$
This follows by factoring the joint density of the winner and the maximum into this term times $\prod_j F(t-\log z_j)$. For unit Laplace noise, $R(x)=1$ at $x\le0$ and $R(x)=e^{-x}/(2-e^{-x})$ at $x\ge0$. Thus with $u=e^{-t}$ the terms are between $\tfrac12\min(1,uz_i)$ and $\min(1,uz_i)$.

Write $\pi_i(t)$ for these conditional probabilities. If $z_i\le z_j$ and $0<\alpha<1$, then
$$
\frac{\pi_i(t)}{\pi_j(t)}\le
2\max(1,u^\alpha)\left(\frac{z_i}{z_j}\right)^\alpha .
\tag{28}
$$
For $u z_j\le1$ the ratio of the minima is just $z_i/z_j$. Otherwise their ratio is at most $(u z_i)^\alpha$ and $z_j\le1$. Sum the cross-multiplied comparisons for $i$ in a final segment $H$ of the count order and $j$ outside it. With $C(t)=2\max(1,u^\alpha)$ this gives
$$
\pi(H)(1-w(H))\le C(t)w(H)(1-\pi(H)),
\qquad \pi(H)\le C(t)w(H)
$$
for $w=w(\alpha)$. A nonnegative increasing list is a nonnegative combination of such final-segment indicators. Consequently
$$
\sum_i \nu_i g_i\le
\mathbb E[C(M)]\sum_i w_i(\alpha) g_i.
$$
For any label $j$ with $z_j=1$, $M\ge X_j$. Hence $\mathbb E[C(M)]\le1+1/(1-\alpha)$ by direct integration of the unit Laplace density. In particular $\alpha=3/4$ gives factor five, and $w(3/4)$ is the Gibbs law at $3\varepsilon/8$. This proves the claimed upper bound by the modified (15). For comparison one also has $\nu_i\ge w_i(1)/4$ coordinatewise, since $\Pr(M\ge0)\ge1/2$ and on this event $\pi_i(t)\ge w_i(1)/2$.

The upper comparison applies more generally to unit noise with $R(x)$ between fixed positive multiples of $\min(1,e^{-x})$ and finite $\mathbb E e^{-3 X/4}$. For that comparison replace the factor two in (28) by the ratio of the constants. A separate survival-ratio check is necessary for privacy.

Finally, the raw separation in §10 works for exponential and Gumbel noise as well. At scale $2/\varepsilon$ in that example the probability that a unit noise exceeds $1/(8b)$ in magnitude is $O(e^{-1/(8b)})$ for all three laws. A union bound over $K$ actions is $o(1)$. This completes Theorem 4.
