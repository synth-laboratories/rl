# What it costs to learn which gaps matter

A small error probability and a small recommendation gap impose different requirements. With a confidence target, a certificate must withstand every alternative with a different winner. With a sample budget, the same recommendation can fail a test for first place and pass every practical accuracy threshold. We study both questions for independent Gaussian observations of variance one.

This is a response to [Lattimore and Szepesvári, Chapter 33, Notes 5, 7 and 9](https://tor-lattimore.com/downloads/book/book.pdf#page=423) and [FRL-836](../../../questions/FRL-836/v1/). We count individual pulls, allow randomized adaptive designs and use natural logarithms. All constants denoted by $C,c$ in uniform bounds are positive numerical constants, possibly different at different occurrences. In particular they do not depend on the number of arms.

## 1. Results

### Fixed confidence

There are $k\ge2$ arms with means in $[0,1]$, a unique best arm $*$ and gaps $\Delta_i=\mu_*-\mu_i$. Ties among the other arms are allowed. We require a correct recommendation with probability at least $1-\delta$ on **every** such instance. Take $0<\delta\le 1/10$ and set
$$
L=\log(1/\delta),\qquad d_i=\Delta_i^{-2}\quad(i\ne *),\qquad
H=\sum_{i\ne *}d_i,\qquad D=\max_{i\ne *}d_i .
$$
Group the positive gaps by $2^{-r}\le\Delta_i<2^{1-r}$, $r=0,1,\ldots$. Write $H_r$ for the mass of a group in units of $d_i$ and
$$
\mathcal E=\sum_{r:H_r>0}\frac{H_r}{H}\log\frac{H}{H_r},
\qquad \ell(D)=\log(e+\log(e+D)).
$$
Use $c^*$ from [Theorem 33.5](https://tor-lattimore.com/downloads/book/book.pdf#page=416). For this class $2H\le c^*\le 8H$. The exact value matters even for a large number of arms.

**Theorem 1 (uniform leading term).** There is a single algorithm, given only the arms and $\delta$, with
$$
c^*(L-\log 4)\ \le\ \mathbb E_\mu\tau\
\le\ c^*L+C\{H[\log(eL)+\mathcal E]+D\ell(D)\}.
\tag{1}
$$
The lower bound applies to every sound policy. The upper bound uses no schedule of forced pulls at times determined by a power of the clock. For example, along *any* sequence with $L\to\infty$ and $\mathcal E+(D/H)\ell(D)=o(L)$, the ratio to $c^*L$ tends to one. The theorem permits much larger $\log k$ than $L$.

The order of the two adaptation terms in the braces can be tested separately. The next theorem gives an additive lower bound **after** paying $c^*L$. We specify the resolution in the gap profile at which this is a uniform obstruction.

**Theorem 2 (cost of resolving the gaps).** Prescribe any finite sequence of nonnegative integer multiplicities $n_r$, $1\le r\le R$, with $n_R>0$ and $\sum n_r=k-1$. For every sound policy there is an instance with between $n_r/2$ and $2n_r$ arms in each of the bands
$$
[2^{-r},\,\tfrac32\,2^{-r}]
$$
and no other positive gaps, on which
$$
\mathbb E_\mu\tau\ \ge\
c^*(L+\tfrac12\log L-C)
+2(1-C e^{-c L})H\mathcal E .
\tag{2}
$$
The bound with the entropy term omitted holds even with the exact prescribed multiplicities. The uncertainty within a band is important. An algorithm tuned to a single multiset of gaps need not pay this half-log penalty. Equations (1) and (2) match the order of the joint remainder on these classes when the two-arm cost is covered by the other terms. We make no claim that the constants multiplying the remainder in (1) are optimal.

For two arms $c^*=8/\Delta^2$, where $\Delta$ is the positive gap. In this case one can isolate the cost of unknown scale much more precisely. Write
$$
b=1-2\delta,\qquad M_j=L+\log j,\qquad
B_j=b\left[\log j+\tfrac12\log M_j+\log(\delta^{-1}+M_j)\right].
$$

**Theorem 3 (the price of a range of gaps).** For each positive integer $G$,
$$
\inf_{\pi\ {\rm sound}}\ \sup_{2^{-G}\le\Delta\le1}
\frac{\mathbb E_\mu^\pi\tau}{c^*(\mu)}
=B_G+O(1).
\tag{3}
$$
The supremum includes both orderings and all admissible common levels. The policy may know $G$ and must remain sound outside the range. The additive constant is universal, jointly in $\delta,G$. For fixed $\delta$ and $G\to\infty$, the answer is $b[\log G+\tfrac32\log\log G]+O(1)$.

For a single policy covering **all** scales there is a different second term. Put
$$
U_j=b\left[\log j+\tfrac12\log M_j+2\log(\delta^{-1}+\log j)\right].
$$
There is a sound policy depending only on $\delta$ with normalized cost at most $U_j+C$ on every band $2^{-j}\le\Delta\le2^{1-j}$, $j\ge1$. Conversely, for every sound policy and each real $u\ge\delta^{-1}$ there is a band with $e^u\le j\le e^{2u}$ and an instance in that band with normalized cost at least $U_j-C$. Thus the simultaneous second term for fixed $\delta$ has coefficient $5/2$ inside the brackets. The converse concerns whole ranges of scales, leaving room for an algorithm to favor particular gaps.

### Fixed budget

Now allow arbitrary real means, including ties. A profile is a vector of $k$ nonnegative gaps with minimum zero. Its orbit contains all permutations and all common shifts of the associated mean vector. For a threshold $s$ we measure the worst probability on that orbit of returning a gap strictly larger than $s$. For expected loss we take the worst expectation on the orbit. We also ask which bounds can hold simultaneously for a **single policy** over any collection of profiles. Without some such uniformity, the infimum of the risk at an individual labeled instance is zero, by recommending its best label regardless of the data.

**Theorem 4 (finite-budget distribution).** At every integer budget $n\ge1$, the recursion in §6 gives matching lower and upper bounds with equality for every nonnegative weighted sum of the orbit tail risks, including the value for expected simple regret. Its supporting inequalities decide simultaneous attainability of all the requested bounds. A finite list of profiles can be replaced by an arbitrary collection using finite sublists. This is a frequentist minimax statement. The weights needed in the recursion are specified by the loss or chosen in the dual problem.

For $J$ specified profiles with largest gap at most $A$ and $0<\epsilon\le1/2$, one finite linear program approximates the entire upper set of attainable risk vectors to a factor $1+\epsilon$ in every coordinate. It also constructs policies. For fixed $k$, its size and the work for rational input are polynomial in $J,n,1+A,1/\epsilon$ and the input bit length. In particular it gives relative accuracy for probabilities exponentially small in $n$. No separation between distinct gap values is required.

**Theorem 5 (tail rates and a finite-sample comparison).** A deterministic game of scalar observations in §7 gives the full region of simultaneously attainable exponential decay rates for the tails. If $\mathcal G_m$ is its nonnegative rate region after $m$ moves and $\mathcal G$ is the limiting closed region, then
$$
(1-k/m)\mathcal G\ \subseteq\ \mathcal G_m\ \subseteq\ \mathcal G
\quad (m>k).
\tag{4}
$$
The same game supplies explicit finite-budget bounds. For example, for one profile and one nontrivial threshold let $v$ be its maximal game rate and $p_n$ the optimal tail probability. Then
$$
-\log p_n=nv+
O\!\left(\sqrt{nv\,k\log(ek)}+k[v+\log(ek)]\right).
\tag{5}
$$
We give a vector form with tunable constants. The upper construction uses a Gaussian exponential identity for an adaptive sequence of smoothed observations. The lower construction lets the opponent choose the conditional means of a change of measure. These estimates need no limit in the gap sizes.

Section 8 gives explicit cases. Theorem 6 in §9 gives the exact price of competing with the static exponent at every fixed arm count. It also gives the exact pointwise minimax exponent normalized by the sum of inverse squared gaps. The sampling rule allows returns. Two pulls on a single three-arm profile already show why optimizing each threshold separately cannot in general give the optimal distribution. A family with three arms makes the common maximum-gap reduction exponentially loose even when the respective risks are optimized.

The first three results use the bounded Gaussian mean class for fixed confidence. The fixed-budget results use unrestricted common shifts or, in §9, pointwise rates for arbitrary means. We do not infer these conclusions for general non-Gaussian models or claim an efficient dependence on a growing $k$ in the finite-budget optimization.

## 2. Preliminaries and relation to earlier work

We rely on one strong external theorem. [Yao, Zhao and Zhou, Theorem 2.2](https://arxiv.org/pdf/2609.13703v1#page=5) give an algorithm with expected cost
$$
C\{H[\log(1/\alpha)+\mathcal E]+D\ell(D)\}
\tag{6}
$$
at confidence error $\alpha<1/10$ in the Gaussian class above. [Aronow, Kallus and Lopatto, Theorems 1.1–1.2](https://arxiv.org/pdf/2609.10529v1#page=3) also resolve the gap-entropy conjecture. We use the former convention for dyadic endpoints. The known order-oblivious lower bound is of order $H(L+\mathcal E)$ on each multiset after label averaging. In particular the general impossibility of a uniform constant multiple of Theorem 33.5 already follows from prior work. We use (6) at low precision to locate useful sample scales, and at high precision only to finish unresolved comparisons or to recover from a poor proposal. A proof that used (6) at full confidence on the original instance would lose the coefficient in (1).

Kaufmann, Cappé and Garivier give the change of measure in [Lemma 1](https://www.jmlr.org/papers/volume17/kaufman16a/kaufman16a.pdf#page=7), a two-arm fixed-confidence bound in [Theorem 6](https://www.jmlr.org/papers/volume17/kaufman16a/kaufman16a.pdf#page=11) and a fixed-budget comparison in [Theorem 12](https://www.jmlr.org/papers/volume17/kaufman16a/kaufman16a.pdf#page=18). The online games of [Degenne, Koolen and Ménard, Theorem 2](https://papers.neurips.cc/paper_files/paper/2019/file/8d1de7457fa769ece8d93a13a59c8552-Paper.pdf#page=6) provide finite-confidence guarantees with a different remainder. For sequential tests, the half-log cost on a fixed interval away from the null has a classical counterpart in [Fellouris and Tartakovsky, Theorem 3.1](https://arxiv.org/pdf/1110.0902v2#page=17), which even tracks overshoot constants. The iterated-log cost near a null goes back to Farrell. For general power-one tests and the distinct Wald and Farrell regimes see [Agrawal, Ram and Ramdas](https://arxiv.org/pdf/2504.19952v3). In §5 we let the number of scales and confidence vary jointly and account for how much null probability remains available at later scales.

For fixed budgets [Zhao, Stephens, Szepesvári and Jun, Theorems 1 and 11](https://proceedings.mlr.press/v202/zhao23g/zhao23g.pdf#page=4) give simultaneous threshold bounds for sequential halving. A limiting game for normalized best-arm **error** exponents and delayed optimal tracking already appear in [Komiyama, Tsuchiya and Honda, Theorems 2, 5 and 7](https://arxiv.org/pdf/2206.04646v3#page=7). [Goldberger](https://arxiv.org/pdf/2607.11635v1) precludes uniform matching of the static error exponent for three or more arms. Our targets include multiple thresholds on the *same* instance. We give finite-sample converses and policies, a relative approximation to the distribution problem itself and a direct quantitative comparison with a scalar-move game. A weighted error exponent alone need not determine any of these finite-budget quantities.

### Gaussian design identities

Use the variables
$$
x>\max_i d_i,\qquad f(x,d)=\frac{xd}{x-d}.
$$
Sums in the fixed-confidence design omit the winner. The least cost to collect one unit of KL against every alternative is
$$
c^*=2\min_x\left(x+\sum_i f(x,d_i)\right).
\tag{7}
$$
Indeed with counts $2x,2y_i$ the least pairwise cost of moving the winner and arm $i$ to equality is $xy_i\Delta_i^2/(x+y_i)$, by completing the square. Its minimizer is between the two means. The alternative set is obtained up to closure by allowing some arm to catch up. Other arms may already be higher at the pairwise minimizer. A unique different best is obtained by an arbitrarily small perturbation, also at a face of the mean cube. This proves (7) by homogeneity. The objective diverges at both ends. Its derivative vanishes exactly when
$$
a_i=\frac{d_i}{x_*-d_i},\qquad \sum_i a_i^2=1.
$$
The left side of the second equation as a function of $x_*$ decreases strictly from infinity to zero. In particular
$$
2D\le x_*,\qquad \|d\|_2\le x_*\le 2\|d\|_2,\qquad f(x_*,d_i)=x_*a_i.
$$
The upper bound follows from $x_*-d_i\ge x_*/2$. Write $C_* = c^*/2$. The exact dual identity for any nonnegative $v$ with $\sum v_i^2=1$ is
$$
C_*-\sum_i d_i(1+v_i)^2
=\sum_i(x_*-d_i)(v_i-a_i)^2 .
\tag{8}
$$
Expand using $(x_*-d_i)a_i=d_i$. Taking $v=a$ gives $H\le C_*\le4H$, or $2H\le c^*\le8H$. The upper endpoint is attained with one challenger.

We also use (7) for nonnegative vectors with some zero coordinates, omitting those coordinates and putting their $a_i=0$. For an all-zero vector the cost is zero.

### A count bound

If a policy has error at most $\alpha$ on every instance, changing an individual arm by at most $C_0\Delta_i$ to make the answer different gives
$$
\mathbb P_\mu(N_i<c_0 d_i\log(1/\alpha))\le C\alpha^c.
\tag{9}
$$
Here and below the pull count is at termination, and the constants can be fixed for $C_0=3$. To see this, consider the event of returning the original answer with fewer than the stated pulls of that arm. It is determined by the first $\lceil c_0 d_i\log(1/\alpha)\rceil$ observations of its tape, all other tapes and the seed. Under the changed instance it has probability at most $\alpha$. The likelihood ratio for those finitely many altered observations has second moment at most $\exp(C_0^2[c_0\log(1/\alpha)+1])$. Cauchy–Schwarz and the original error bound prove (9) for small $c_0$. The same argument applies to the winner with $D$ in place of $d_i$ if it can be lowered below the runner-up. If there are several runners-up, break their tie by an infinitesimal perturbation. The probability of recommending the old winner at the limiting tied instance is at most $\alpha$ by continuity at each bounded time followed by monotone convergence. Use this probability in place of the bound at a strict alternative. The count bound is needed only where such changes stay in the mean cube.

## 3. A uniform high-precision certificate

### 3.1. The algorithm

Use (6) alone at error $\delta/2$ below a sufficiently large numerical cutoff $L_0$. Above that cutoff write $l=\log L$. All parameters below are functions of $L$ and the observations. Constants in the construction can be chosen once in the order indicated. In particular none depend on the instance.

**Two independent pilot runs.** To avoid mean-cube boundaries, simulate the pilot observations by replacing each reward $X$ by
$$
X/2+1/4+Z\sqrt{3}/2
$$
with independent standard normal $Z$. This costs one pull, halves the gaps, preserves unit variance and shifts every dyadic group by one. Use (6) twice independently at error $L^{-P}$. Keep the proposed winner $j$ of the first run and the counts $T_i$ of the second. Here $P$ is a sufficiently large universal constant. The expected pilot cost is $O(B)$, with
$$
B=H(l+\mathcal E)+D\ell(D).
$$
For every challenger separately, (9) on the transformed instance bounds the probabilities of $T_i<Kl d_i$ and $T_*<Kl D$ by $O(L^{-24})$, for any fixed large $K$ by choosing $P$ large enough. One can raise an arm to slightly above the winner, or lower the winner to slightly below the runner-up. We never take a union bound over the challengers.

**Fresh rough measurements.** Pull each arm another $T_i$ times using the original observations. For $i\ne j$ put $s_i=\min(T_i,T_j)$. Let $g_i$ be the difference between the new means of $j$ and $i$. For $s_i=0$ or $g_i<\sqrt{l/s_i}$ set $p_i=0$. Otherwise set
$$
p_i=\max(1,g_i^{-2}).
$$
In particular, $\sum p_i\le k+\sum T_i/l$. The pilot data have now served their purpose. The observations in the next step are independent of all of them.

**Main comparison.** Ignore $p_i=0$ for now. If all are zero skip to the finish with every challenger unresolved. Otherwise set $b_0=\|p\|_2$, $q_0=\lceil L\rceil$ and
$$
\Lambda=L+5\log L+20.
$$
Use a fresh tape per arm. Take an initial prefix of $\lceil q_0 p_i\rceil$ observations of each positive challenger and $\lceil q_0\max p_i\rceil$ of $j$. Estimate each positive challenger's inverse squared gap by the inverse squared difference of these means, clipped to $[p_i/2,2p_i]$. Use $2p_i$ for a zero difference. Denote the resulting vector by $\tilde d$, filling in zero for ignored arms. Solve (7) with this vector, writing $x_0$ for the minimizing count parameter and $v_i=\tilde d_i/(x_0-\tilde d_i)$.

Increase the count of $j$ to
$$
n_0=\lceil q b_0\rceil,\qquad q=\lceil 2\Lambda x_0/b_0\rceil,\qquad x=n_0/(2\Lambda).
$$
Here $x_0\ge\max p_i$, $b_0/2\le x_0\le4b_0$, and $0\le x-x_0\le b_0/\Lambda$. This always includes its prefix. For each positive challenger use the grid
$$
n_i=\lceil r p_i\rceil,\qquad q_0\le r\le\lceil16\Lambda\rceil,\quad r\text{ integer}.
$$
Starting at the prefix, stop increasing that count on the first success of the test
$$
\bar X_j(n_0)-\bar X_i(n_i)
\ \ge\ \sqrt{2\Lambda(1/n_0+1/n_i)} .
\tag{10}
$$
A success resolves the challenger. Keep as unresolved all failures at the cap and all ignored arms. This reuses the prefix inside the test. It does not reuse the rough measurements.

**Finish.** If the unresolved set is empty, return $j$. Otherwise race two fresh copies of (6) at error $\delta/4$, one on $j$ and all unresolved arms and the other on the full instance. Alternate their pulls and return the first answer. The race ensures termination even on a history that leaves a tied subproblem.

If $j$ is wrong, only the comparison to the true winner matters for preserving it in the reduced problem. Conditional on the pilot and rough measurements, the two grids for that comparison have at most $(8\Lambda+2)(16\Lambda+2)$ pairs. For each fixed pair a false positive costs at most $e^{-\Lambda}$ in probability. Thus removal of the true winner has probability at most $\delta/2$ for $L\ge L_0$. On its complement the reduced problem contains the unique winner. The two fresh algorithms contribute at most $\delta/2$ in total error by conditioning on the previous data. This argument handles selection of the prefix-based design without any factor of $k$ in the logarithmic threshold.

### 3.2. Local accuracy and moment bounds

A wrong proposal has probability at most $L^{-P}$. Given any proposal, the main comparison costs at most $C L\sum p_i$ pulls. The cap on $\sum p_i$ and independence of the count pilot from the proposal show that the expected contribution of wrong proposals to the main cost is $O(B)$. Their finishing cost is at most twice the full-instance cost in expectation, multiplied by their probability. It is also $O(B)$.

In the rest of this section condition on the correct proposal. Then for each $i$,
$$
\mathbb P(|p_i-d_i|>d_i/25)\le C L^{-24},
\qquad \mathbb E p_i^2\le C d_i^2.
\tag{11}
$$
For the first assertion use (9), then the conditional Gaussian variance at most $2/s_i$ and a large fixed $K$. For the second, on $g_i\ge\Delta_i/2$ the positive estimate is at most $4d_i$. On $g_i<\Delta_i/2$ its positive value is at most $1+s_i/l$, and the conditional probability is at most $\exp(-s_i/(16d_i))$. This proves the moment bound even on a very poor count pilot. In particular
$$
\mathbb E b_0\le C\|d\|_2,\quad
\mathbb E n_0\le C L x_*,\quad
\mathbb E n_i\le C L d_i.
\tag{12}
$$
Ignored counts are zero. On a skipped main comparison take all counts zero.

Write $S_i(t)$ for the centered partial sum on the main tape of arm $i$, with $S_0$ denoting the winner's sum. Use $S_i,S_0$ without arguments for their values at the terminal main counts. Each has mean zero and second moment equal to the expected count. Indeed conditional on the rough design the caps are finite. The main decisions are predictable with respect to the observations so far, including the sampling of every prefix. Apply the stopped sum and stopped square identities and then integrate (12).

For each arm separately call a path good for $i$ if the first accuracy event in (11) holds and all of the following Gaussian deviations hold. At every point of its own grid, the winner's grid and the winner's prefix, bound the corresponding centered sum in absolute value by $C_1\sqrt{t l}$ at count $t$. Bound increments between adjacent points of the challenger grid by $C_1\sqrt{(p_i+1)l}$. Conditional on the rough design these are fixed points and intervals. A large fixed $C_1$ gives failure probability $O(L^{-20})$ per arm counting all these conditions. We write $\rho=\sqrt{l/L}$ and take $L_0$ large relative to $C_1$. On a good path,
$$
\tilde d_i=d_i(1+O(\rho)),\quad
x_0\ge 2\tilde d_i,\qquad
x\ge x_0,\qquad
\left|\bar X_j(n_0)-\bar X_i(t)-\Delta_i\right|\le C\rho\Delta_i
\tag{13}
$$
for every grid count $t$. The estimate is inside the clipping interval. The first test fails since $t/(2\Lambda)<0.6d_i$. At the cap $t/(2\Lambda)>7d_i$ and $x>1.9d_i$, so the test passes. Thus the probability of remaining unresolved is $O(L^{-20})$ for each arm.

If the unresolved set is $R$, its reduced-instance parameters obey
$$
\mathbb E H_R\le C L^{-20}H,\qquad H_R\mathcal E_R\le H\mathcal E,\qquad D_R\ell(D_R)\le D\ell(D).
$$
Use zero for the empty set. The middle inequality holds because total mass times entropy is increasing in every group mass, by differentiation or continuity at zero. The first copy in the race therefore bounds the expected finishing cost by $O(B)$.

### 3.3. Why the sampling fluctuations cost only a logarithm

A bound using absolute errors throughout would lose order $\sqrt L$ per unit of complexity. We keep the linear terms until taking expectations. On a good path for $i$ put $y=n_i/(2\Lambda)$ and $e=S_0/n_0-S_i/n_i$. At the final and preceding grid points let $d'$ denote the inverse square of the observed difference using the corresponding counts. The final test says $y\ge f(x,d'_{\rm final})$. The preceding failure gives the opposite strict inequality with the preceding $y,d'$. Both use $x>d'$ by (13). The two values of $y$ differ by $O(d_i/L)$. The change in the centered challenger mean is at most
$$
C\left(\frac{\sqrt{(p_i+1)l}}{L d_i}+\rho\Delta_i\frac{p_i+1}{L d_i}\right)
\le C\Delta_i\frac{\sqrt l}{L}
$$
by the increment condition and the lower bound on both counts. The winner data do not change. On this range the derivative $f_d=x^2/(x-d)^2$ is bounded, so
$$
y=f(x,d'_{\rm final})+O(d_i\rho^2),\qquad
d'_{\rm final}=d_i-2d_i^{3/2}e+O(d_i\rho^2).
\tag{14}
$$
We have $x/x_0=1+O(1/L)$. In particular $y=d_i(1+v_i)(1+O(\rho))$ because $f(x_0,\tilde d_i)=\tilde d_i(1+v_i)$ and the absolute logarithmic sensitivity of $f$ to $x$ is $d/(x-d)$.

At fixed $x_0$ the exact tangent remainder is
$$
f(x_0,z)=(1+v_i)^2 z-x_0v_i^2+
\frac{(1+v_i)^2(z-\tilde d_i)^2}{x_0-z}.
\tag{15}
$$
Since $f$ decreases in $x$, substitute (14) at $x_0$ to obtain
$$
n_i+2\Lambda x_0 v_i^2
\le 2\Lambda d_i(1+v_i)^2+
2\sqrt{d_i}(1+v_i)S_i
-2\sqrt{d_i}\,v_i(1+v_i)S_0+C d_i l.
\tag{16}
$$
Indeed the linear term before replacing the denominators is
$2d_i^{3/2}(1+v_i)^2(S_i/y-S_0/x)$.
For the first coefficient use the estimate of $y$. For the second use
$d_i(1+v_i)/x=v_i(1+O(\rho))$.
The leading noise terms before these replacements have absolute value at most $C d_i\sqrt{Ll}$ by (13) and the centered-sum bounds. The relative error costs $O(d_i l)$. The remainder of (15) has the same cost after scaling.

For a skipped comparison define $x_0=0$ and use $v=a$ in the analysis. Otherwise use the actual $v$, so in either case $\sum v_i^2=1$. On bad paths
$$
n_i+2\Lambda x_0v_i^2\le C L p_i,
$$
since $x_0v_i^2\le 2\tilde d_i$ when the design is nonempty. Their total expected contribution on the left of (16) is $O(H)$ by (11) and Cauchy–Schwarz.

Sum (16) on the good coordinates, extend the leading nonnegative terms on the right to all coordinates, and apply (8). Their sum is at most
$$
2\Lambda C_*-\Lambda x_*\sum_i(v_i-a_i)^2 .
$$
The actual winner count differs from the sum of the winner charges $2\Lambda x_0 v_i^2$ by at most $2b_0$. The changes from replacing $v$ by $a$ in the two noise coefficients on good paths are bounded in total by
$$
\tfrac12\Lambda x_*\sum_i(v_i-a_i)^2
+\frac{C}{\Lambda x_*}\sum_i d_i(S_i^2+S_0^2).
$$
This follows from the Lipschitz bounds on $1+v$ and $v(1+v)$ for $0\le v\le1$ and the square inequality. The second term has expectation $O(H)$ by (12) since $d_i\le x_*$. The first is covered by the design loss. With the now deterministic coefficients, extending the noise terms to all paths gives zero expectation. The absolute expected error of this extension is at most
$$
C L^{-10}\left(\sum_i \sqrt{d_i L d_i}
+\sqrt{Lx_*}\sum_i\sqrt{d_i}a_i\right)=O(H)
$$
by Cauchy–Schwarz and $\sum a_i^2=1$. This step uses the factor $a_i$ in the common noise term.

It follows that the main comparison costs at most $2\Lambda C_*+O(Hl)=c^*L+O(Hl)$ in expectation conditional on the correct proposal. Together with the pilot, finishing and wrong-proposal bounds this proves (1). The constants in this proof are deliberately conservative. The small remainder is a statistical guarantee and does not assert practical performance of the numerical cutoffs.

## 4. A lower bound that keeps the leading constant

Taking a maximum of separate lower bounds can hide an additive cost. We compare each instance to a collection of ties for which the KL charges sum to exactly the expected number of pulls.

### 4.1. A family of comparison experiments

Use the optimal $x_*,a$ at $\mu$ and put
$$
\lambda_i=2d_i(1+a_i)^2,\qquad
m_i=\frac{\mu_*+a_i\mu_i}{1+a_i}
=\mu_*-\frac{1}{x_*\Delta_i}.
$$
Let $P_\mu$ be the stopped data law, including the recommendation, and $Q_i$ the corresponding law when the winner and arm $i$ both have mean $m_i$ and all other means stay fixed. Allow the observation of nontermination under $Q_i$. For finite expected cost under $P_\mu$, the Gaussian likelihood formula gives
$$
\sum_i\lambda_i\,{\rm KL}(P_\mu\|Q_i)
=\sum_i(\mathbb E_\mu N_i+a_i^2\mathbb E_\mu N_*)=\mathbb E_\mu\tau,\qquad
\sum_i\lambda_i=c^* .
\tag{17}
$$
The density on finite histories is the product of the one-step likelihood ratios. The centered part has zero expectation by square integrability of the stopped sum, so no finiteness assumption on the comparison stopping time is required. Under $Q_i$ the probability of ever returning the original winner is at most $\delta$, by approximation from instances with another unique best.

Use a prior $\Pi$ supported on the interior instances described below, with the best label fixed. This is a device for proving existence of a hard frequentist instance. Write $W_i=\mathbb E_\Pi\lambda_i$ and integrate the $i$th comparison using the probability measure $\Pi_i$ with density $\lambda_i/W_i$ relative to $\Pi$. Conditional on
$$
q_i=(m_i,(\mu_h)_{h\ne *,i}),
$$
the comparison law is fixed. By the chain rule, averaging the KL divergence in (17) under $\Pi_i$ gives the sum of the divergence of the conditional mixture from that comparison law (averaged over $q_i$) and $I_{\Pi_i}(\mu;\mathcal H\mid q_i)$, where $\mathcal H$ is the stopped history. The first term is at least the binary divergence $\operatorname{kl}(1-\delta,\delta)\ge L-C$ by considering return of the original winner. We will lower-bound the information term. If the prior expected cost is infinite the desired existence statement follows at once, since the prior below uses only finitely many scales bounded away from zero.

### 4.2. Multiplicities and the continuous coordinate

Set $s_r=2^{-r}$, $w_r=n_r4^r$, $W=\sum w_r$. Suppress empty groups. Call a group large if
$$
n_r\ge K_1(R-r+1)^2
$$
for a fixed sufficiently large numerical $K_1$. Small groups retain their labels and counts. Pool all labels of the large groups. For each pooled label independently draw its group with probabilities proportional to $n_r$ among the large groups. Condition the joint draw on the count in each such group being in $[n_r/2,2n_r]$. This event has probability at least $1/2$, since the binomial tail bounds sum to at most $\sum_{h\ge1}2\exp(-K_1 h^2/12)$. The construction also works with no pooled labels. For the version without the entropy term simply keep every group fixed.

Independently, sample the best mean uniformly in $[7/8,7/8+s_R/32]$. For each challenger in group $r$, choose its mean uniformly by subtracting an independent uniform value in $[1.1s_r,1.3s_r]$ from $7/8$. This gives the required bands, $d_i\asymp4^r$ and $H\asymp W$ pointwise. In particular (9) applies to each challenger.

For a given label $i$ let $p_r$ denote its group probabilities *before* conditioning the counts. Define
$$
\pi_r=\frac{p_r4^r}{\sum_s p_s4^s},\qquad
Z_i=(7/8-\mu_i)/s_r,\qquad J_i=r.
$$
We have $W_i\asymp \sum_r p_r4^r$. For pooled labels this uses exchangeability given the counts and their two-sided bounds. For a fixed label group the assertion follows directly. We claim that
$$
\mathbb E_{\Pi_i}\left[\log\frac{f_{\Pi_i}(J_i,Z_i\mid q_i)}{\pi_{J_i}}\right]\le C ,
\tag{18}
$$
where the conditional density uses counting and Lebesgue measure. Although the comparison center depends on the unknown gaps, conditioning on it costs at most a constant in (18).

To verify this, hold all the challengers fixed, differentiate the optimal $x_*$ with respect to the best mean, and write the derivative as $x_*'$. The optimizer is smooth, increasing in each $d_h$ and homogeneous of degree one, all from its defining equation. Hence $|x_*'|\le2\sqrt D\,x_*$ and
$$
\frac{\partial m_i}{\partial\mu_*}
=1+\frac{d_i}{x_*}+\frac{x_*'}{x_*^2\Delta_i}
\ge 1+\frac{d_i-2\sqrt{Dd_i}}{x_*}\ge\tfrac12 .
$$
Moreover $0\le\mu_*-m_i\le 1/(2\sqrt D)\le 3s_R/4$. After changing variables from the best mean to $m_i$, the latter has density at most $C/s_R$ on a fixed interval of length $C s_R$. Before conditioning the counts the other challengers have a product law independent of $J_i,Z_i$. The conditioning multiplies the joint density by at most two, and the tilt by at most $C4^r/W_i$. Thus the joint law of $(J_i,Z_i,q_i)$ under $\Pi_i$ is dominated by a constant times a product law. Its factors are the probabilities $\pi_r$, the uniform law on $[1.1,1.3]$, the uniform law on the indicated interval for $m_i$, and the original product law of the other challengers. Its divergence from that product is bounded. Dropping the marginal divergence of $q_i$ and absorbing the fixed interval length proves (18).

### 4.3. Recovering both resolutions

For a centered Gaussian tape with partial sums $S_t$ and $h>0$,
$$
\mathbb P\!\left(\sup_{t\ge h}|S_t|/t\ge z\right)\le2e^{-hz^2/2},\qquad
\mathbb E\sup_{t\ge h}|S_t/t|^2\le4/h.
\tag{19}
$$
Use the exponential martingales of slopes $\pm z$ and integrate. The supremum is over positive integer times. From (9) and (19), except with probability $Ce^{-cL}$ at each instance, the final sample mean of $i$ identifies its group and $N_i\ge c_0 L d_i$. For example choose the nearest of the disjoint intervals $[1.1s_r,1.3s_r]$ to $7/8-\bar X_i$. Error below $s_r/10$ suffices. Use arbitrary defaults if unsampled. On this good event the estimate $\hat Z=(7/8-\bar X_i)/s_{\hat r}$ has squared error, multiplied by the good-event indicator and then averaged, at most $C/L$. These are uniform statements under the original instance laws, so they hold after the parameter tilt as well.

Consider the following density for $(J_i,Z_i)$ given the history. Mix with equal weights the reference $\pi_r$ times the uniform density on $[1.1,1.3]$, and a point mass on $\hat r$ times the normal density of mean $\hat Z$ and variance $1/L$. Its log density at the truth is at least $\log\pi_{J_i}-C$ everywhere and at least $\tfrac12\log L-C-L(Z_i-\hat Z)^2/2$ on the good event. Replacing the posterior by this density in the information formula gives a lower bound by nonnegativity of conditional divergence. Thus (18), (19) and data processing yield
$$
I_{\Pi_i}(\mu;\mathcal H\mid q_i)
\ge \tfrac12\log L-C+
(1-C e^{-cL})\mathbb E_{\Pi_i}\log(1/\pi_{J_i}).
\tag{20}
$$
The exponential error times $\log L$ is bounded. In particular no factor involving the *number* of available bands was lost to decoding errors.

Multiply by $W_i$ and sum. For the fixed-group version this proves the asserted bound without the entropy term. For the pooled version write $W_{\rm p}$ for $\sum w_r$ over large groups. On each realization,
$$
\sum_i \lambda_i\log(1/\pi_{J_i})
\ \ge\ 2\sum_{\rm large} H_r\log(W_{\rm p}/w_r)
\ \ge\ 2H\mathcal E-C H.
\tag{21}
$$
Indeed $H_r\asymp w_r$ on occupied bands, and the cost of replacing $W_{\rm p}$ by $W$ in the sum is at most $C W_{\rm p}\log(W/W_{\rm p})\le C W$ (zero with no pool). For small groups $w_r/W\le K_1(R-r+1)^2 4^{r-R}$. Their total normalized entropy contribution is bounded using $t\log(1/t)\le C\sqrt t$ and summing the geometric tail. This proves (21). Combining (17), (20) and (21) in prior expectation, using zero for a negative coefficient on the nonnegative information about groups, proves (2) on at least one realization after adjusting the numerical constant. This proves Theorem 2.

## 5. Two arms, finite ranges and simultaneous adaptation

We prove Theorem 3. In an upper bound pull pairs and use their differences divided by $\sqrt2$. These observations are independent with unit variance and mean $\theta=\pm\Delta/\sqrt2$. For the lower bound restrict to means $1/2\pm\Delta/2$. Subtract $1/2$ from each observation and change its sign on the second arm. Even with adaptive sampling these give independent unit-variance observations with mean $\theta=\pm\Delta/2$. At any stage this transformation is invertible given the seed and the past. In both reductions the normalized expected cost is
$$
\frac{\theta^2}{2}\mathbb E_\theta T
$$
where $T$ counts the resulting observations. One may add a compulsory opening pull to a randomized rule that sometimes stops at time zero, at bounded normalized cost.

### 5.1. A collection of linear boundaries

Let $S_t$ now denote the sum of the observed standardized variables. For a positive slope $s$ use the two tests
$$
\pm s S_t-t s^2/2\ge A .
\tag{22}
$$
For positive drift the wrong test ever crossing costs at most $e^{-A}$ by the exponential supermartingale, and analogously for negative drift. Always stop at the first crossing and choose the indicated sign. With $s$ within a relative error $C/\sqrt M$ of the positive drift $\theta$, and relative error also at most $1/4$, the positive test has expected cost bounded by
$$
\frac{\theta^2}{2}\mathbb E_\theta T_s
\le \frac{A+C}{1-(s/\theta-1)^2}.
\tag{23}
$$
Here $s,\theta\le1$. The log likelihood random walk has mean increment $s\theta-s^2/2$ and standard deviation $s$. Its passage time is integrable by a Gaussian tail bound on its partial sums. The mean overshoot is bounded uniformly. Given the past, the mean excess of a normal increment over a remaining nonnegative distance, conditional on crossing, is at most a constant. For a nonnegative standardized threshold $z$, the ratio $\mathbb P(Z>z+t)/\mathbb P(Z>z)$ is at most $e^{-t^2/2}$ for $t\ge0$, by translating the normal density. For a negative standardized threshold use the bound on the mean increment and the crossing probability of at least $1/2$. Sum at the first passage and apply the stopped sum identity to obtain (23).

For a band of drifts corresponding to gaps $[2^{-j},2^{1-j}]$, a uniform grid with $N\asymp\sqrt M$ points supplies such a slope. If the error budget on that band is $w$, use $A=\log(N/w)$ for each point. Thus for $A=O(M)$ the expected normalized cost is at most $A+O(1)$. Countably many grids cause no issue when the thresholds tend to infinity and the slopes to zero. At each finite time only finitely many can cross and there is no positive probability of an exact tie between signs.

For (3), put $M=M_G$, $\eta=\min(\delta/2,1/M)$, and guess uniformly at time zero with probability $2(\delta-\eta)$. On continuation use grids for the first $G$ bands with $w=\eta/(2G)$ per band, $N\asymp\sqrt M$. Spend the other $\eta/2$ on grids for all later bands with summable positive weights, for example geometrically decreasing. A finite grid of fixed relative precision at each later band suffices. Thus the rule is sound with finite expectation everywhere. On the target range its normalized cost is at most
$$
(b+2\eta)\{\log G+\tfrac12\log M+\log(1/\eta)+C\}\le B_G+C.
$$
The last step uses $\eta M\le1$.

### 5.2. A single boundary family for every scale

Use $N_j\asymp\sqrt{M_j}$ and take
$$
w_j=\frac{c_1}{j(\delta^{-1}+\log j)^2}.
$$
An integral comparison gives $\sum_j w_j\le\delta/2$ with small universal $c_1$. Write $A_j=\log(N_j/w_j)$. Under zero drift let $a$ be the probability that this family ever stops. Then $a\le\delta$. Add a uniform initial guess with probability $(2\delta-a)/(1-a)$ and otherwise run the family. Its total null stopping probability is exactly $2\delta$, split equally between signs. Coupling observations by adding a constant to each increment shows that the probability of stopping with a negative decision is nonincreasing in drift, so the procedure is sound. The calibration is an instance-independent real constant. It can also be approximated by finite integrations. The omitted grids cost at most twice their remaining weights, and a retained slope has null crossing probability after time $h$ at most $2e^{-hs^2/8}$ for the two signs, using slopes $\pm s/2$ in the martingale inequality. These estimates allow exact randomization by comparing successively refined bounds with an independent uniform variate.

For $\log j\le\delta^{-1}$, (23) suffices even without credit for early stopping, since $\delta A_j=O(1)$. Otherwise let $h=\lfloor\theta^{-2}/j^2\rfloor$, taking positive drift by symmetry. Under zero drift the probability of stopping after $h$ but at finite time is $O(1/M_j)$. Indeed the bands above $j/2$ contribute at most twice the sum of their weights, and the earlier bands contribute at most
$$
Cj\sqrt{M_j}\exp(-c\,2^j/j^2).
$$
This follows from the late crossing estimate since $s^2\ge c2^{-j}$ on those earlier bands. In this regime $M_j=O(\log j)$. Changing the drift up to $h$ costs at most $C/j$ in total variation by Gaussian KL. Thus $\mathbb P_\theta(T>h)\le b+C/M_j$.

Charge the first $h$ observations in full, then use the boundary with the nearby positive slope. On survival its remaining distance at $h$ is at most $A_j+s|S_h|+hs^2/2$. The unconditional mean of the last two terms is $O(1)$ since $\theta^2h\le j^{-2}$. Apply the overshoot argument conditionally to the future increments. It gives
$$
\frac{\theta^2}{2}\mathbb E_\theta T
\le \frac{(b+C/M_j)A_j+C}{1-O(1/M_j)}+O(1)
\le U_j+C .
$$
As in (23), the actual denominator before bounding is at least $15/16$.

### 5.3. How to charge the null probability at each scale

Here is a lower-bound argument for both assertions. Take the centered lower-bound experiment at positive drift and let $P_0$ be its zero-drift law. Continuity at finite times from either side gives
$$
P_0(T<\infty)\le 2\delta .
\tag{24}
$$
The true algorithm must stop with the right sign with high probability for arbitrarily small nonzero drift on both sides. We may suppose finite expected duration at the parameters being tested.

Consider consecutive bands $j$ from a finite set $\mathcal J$ and a parameter $M\ge2$ as specified below. In each band place $N=\lceil\sqrt M\rceil$ equally spaced grid points for the **gap** in $[1.1\,2^{-j},1.4\,2^{-j}]$, taking both endpoints. Index all the points by $h$ in order of *decreasing* drift, put $\theta_h=\Delta_h/2$ and $V_h=(\theta_h^2/2)\mathbb E_h T$. Define
$$
t_h=\lceil c_2 M/\theta_h^2\rceil,\qquad
A_h=\{t_h\le T<\infty\},\qquad p_h=P_h(A_h)
$$
with a small fixed $c_2>0$. From the terminal mean $S_T/T$ choose the nearest grid drift with index $\hat h$, using any convention for $T=0$. On finite stopped paths assign
$$
w_h=\frac{1}{5(1+|h-\hat h|)^2},\quad
q_h=\mathbb E_0[\mathbf 1_{A_h}w_h],\qquad Q_h=\sum_{k>h} q_k.
$$
Here the letter $w$ denotes decoder weights, distinct from the earlier test budgets. Because the weights sum to at most one and $t_h$ is nondecreasing,
$$
\sum_h q_h\le2\delta,\qquad
Q_h\le P_0(t_h\le T<\infty).
\tag{25}
$$

We use grids with $\log(|\mathcal J|N)\le C M$. On $A_h$ the expected log loss of this decoder, with the indicator included, is bounded uniformly. Indeed if the terminal mean is within a sufficiently small fixed multiple of $\theta_h$ of the truth, the nearest point is in the same band and
$$
|h-\hat h|\le C(1+\sqrt M\,|S_T/T-\theta_h|/\theta_h).
$$
Apply (19) from $t_h$ onward. The remaining event inside $A_h$ has probability at most $C e^{-c M}$ and its log loss is $O(M)$. The stopped log likelihood has mean $V_h$. Jensen's inequality on $A_h$ applied to the weighted comparison integral $q_h$, and on its complement applied to the unweighted comparison integral of mass at most one, now give
$$
V_h\ge p_h\log(p_h/q_h)-C .
\tag{26}
$$
To see the sign of the weight term explicitly, for likelihood ratio $R$ on finite paths,
$\mathbb E_h[\mathbf 1_{A_h}\log R]\ge p_h\log(p_h/q_h)+\mathbb E_h[\mathbf 1_{A_h}\log w_h]$.

For each band use the same short time $a_j=\lfloor4^j/M^2\rfloor$ and upper time $z_j=\lceil 10 M4^j\rceil$. For $c_2$ small and $M$ sufficiently large $a_j<t_h\le z_j$. Total variation up to $a_j$ costs at most $C/M$. Between $a_j$ and $t_h$ use Cauchy–Schwarz with the null likelihood second moment at $t_h$. Consequently
$$
p_h\ge b+Q_h-C/M-e_j,\qquad
e_j=C\exp(c_2 M/2)\sqrt{P_0(a_j<T\le z_j)}.
\tag{27}
$$
In fact subtract $P_h(T<t_h)$ from one, compare the early part to $P_0(T<t_h)$ and use (25) for the null mass left after that time. The ceiling costs a bounded factor in the second moment. A positive integer belongs to at most $C\log(eM)$ of the intervals $(a_j,z_j]$, by their geometric endpoints. Thus
$$
\sum_{j\in\mathcal J} e_j^2\le C e^{c_2 M}\delta\log(eM).
\tag{28}
$$

Call a band good when $e_j\le1/M$. For a good point and $V_h\le C_2 M$, (26) and (27) imply
$$
q_h\ge c\exp\{-V_h/b+c_3 V_h Q_h\}.
\tag{29}
$$
Indeed $p_h\ge b+Q_h-O(1/M)$ with $4/5\le b\le b+Q_h\le1$. Inverting this inequality for large $M$ gives $1/p_h\le1/b-c_3 Q_h+O(1/M)$. Constants may depend on the fixed numerical $C_2$.

The extra $Q_h$ is essential. To keep the argument explicit, if $q_h\ge z_h' e^{aQ_h}$ on any subset of ordered points, with $a>0$ and $a z_h'\le e^{-2a\delta}$, then
$$
\sum_{\rm subset} z_h'\le C\min(1/a,\delta).
\tag{30}
$$
In fact
$e^{-aQ_h}(1-e^{-a q_h})\ge c a z_h'$,
using $1-e^{-t}\ge c\min(t,1)$. Summing the left side over *all* points telescopes to $1-\exp(-a\sum q_h)$. This is the constraint on the total probability of stopping at later scales. It is stronger than just summing the individual lower bounds with $Q_h$ discarded.

### 5.4. Using the constraint

**One window.** Take $\mathcal J=\{1,\ldots,G\}$ and $M=M_G$. For large $M$ at least half the bands are good by (28), since $\delta/G=e^{-M}$. Write $V=\max_h V_h$. The claim is immediate if $V>10 M$ for large $M$. Otherwise (29), with $V$ in place of $V_h$ by monotonicity of the exponent for small $c_3$, gives $q_h\ge c e^{-V/b}$ on good points. Summing first without the exponential correction gives $V\ge c M$ by (25). Now take $a=c_3 V$ and $z'_h=c e^{-V/b}$. The condition $a z_h'\le e^{-2a\delta}$ holds for small fixed $c_3$ and large $V$. Applying (30) gives
$$
G\sqrt M\,e^{-V/b}\le C\min(1/M,\delta).
$$
Taking logs proves the lower bound in (3). Bounded $M$ is covered by increasing the universal additive constant.

**Simultaneous bands.** Take all integers from $\lceil e^u\rceil$ through $\lfloor e^{2u}\rfloor$ and $M=u$. Now $u\ge\delta^{-1}$, so $M_j\asymp u$ in these bands. For large $u$ the good bands satisfy
$$
\sum_{\rm good\ j}\frac{1}{j}\ge c u,
$$
since (28) bounds the excluded sum by $C u^2 e^{(c_2-1)u}\log(eu)$. On this block $U_j=b(\log j+\tfrac52\log u)+O(1)$. Suppose all the point costs satisfy $V_h\le b(\log j+\tfrac52\log u)-t$ for some $t\ge0$. Reducing $t$ to at most $u/4$ if needed, the right side is between $c u$ and $C u$. Substitute that upper bound for $V_h$ in (29). This gives (30) on the good points with
$$
a=c_4 u,\qquad z'_h=c\,e^{t/b}/(j u^{5/2}),
$$
where $c_4$ is a small universal constant. The size restriction in (30) follows from $j\ge e^u$ and $t\le u/4$. Summing over the $N$ points per band gives
$$
c\,e^{t/b}\frac{\sqrt u}{u^{5/2}}\sum_{\rm good\ j}j^{-1}
\le C/u.
$$
Hence $t$ is bounded by a universal constant. For sufficiently large $u$, truncation at $u/4$ could not have been necessary. Bounded $u$ again needs only an increase in the constant. This proves the simultaneous lower bound and completes Theorem 3.

## 6. The whole fixed-budget law

### 6.1. Profiles and decisions

For this part let $\mathcal P$ be any collection of finite gap profiles with a common $k$. For a profile $p$ let $\Theta_p$ consist of the permutations of its *negative* gap vector, so $\max_i\theta_i=0$. The unknown mean is $\theta+\beta\mathbf 1$, with unrestricted $\beta\in\mathbb R$. Repeated permutations can be counted with multiplicity when averaging. For a threshold $s\ge0$ the loss of recommending $a$ is
$$
\ell_{p,s}(\theta,a)=\mathbf 1\{-\theta_a>s\}.
$$
Only thresholds at distinct gap values below the maximum are needed. Ties give the corresponding jumps. Put $R_{p,s}$ equal to the supremum of the expected loss on the orbit. We call a bound vector feasible if there is one policy attaining all its upper bounds. In particular there is no need to tell the policy which member of $\mathcal P$ generated the data. The singleton version describes performance with a design tailored to a profile but with unknown labels and level.

The feasible upper set also describes expected simple regret. Indeed, for distinct gaps $0=g_0<\dots<g_d$, the expectation is exactly
$$
\sum_{i=0}^{d-1}(g_{i+1}-g_i)\mathbb P(\Delta_{\rm rec}>g_i).
\tag{31}
$$
An all-zero profile has zero loss. Taking separate suprema inside the sum might in general change the problem. The reduction below shows that optimal designs can be made uniform on each orbit, so this change does not affect the minimum. More generally any nondecreasing loss of the gap is handled by its increments.

### 6.2. Removing the common level

Let $a_t$ be the sampled arm and $Y_t$ its reward. At $t\ge2$ write
$$
Z_t=\sqrt{\frac{t-1}{t}}\,(Y_t-\bar Y_{1:t-1}),\qquad
u_t=\frac{(t-1)e_{a_t}-N(t-1)}{\sqrt{t(t-1)}}.
$$
Here $N(t-1)$ is the vector of counts before this pull and $e_a$ is a coordinate vector. A policy using only contrasts, earlier actions and independent randomness observes
$$
Z_t=\theta^\top u_t+\xi_t
\tag{32}
$$
with independent standard normal innovations. In fact the chronological reward noises can be generated as an iid tape before choosing the arms. Their contrasts are an orthonormal system, and earlier actions and contrasts are functions of the preceding noise contrasts and the seed. At time one set $u_1=0$ and supply no data. For any action sequence, adaptive or fixed, the pathwise identities are
$$
\sum_{t=2}^n u_t u_t^\top
=\operatorname{diag}N(n)-N(n)N(n)^\top/n,\qquad
\sum_{t=2}^n u_t Z_t=\sum_{t=1}^n e_{a_t}(Y_t-\bar Y_{1:n}).
\tag{33}
$$
Both follow by centering the corresponding columns and using the orthonormal basis.

For a finite list of profiles of diameter at most $A$ there is no improvement in the worst risks from observing the absolute level. Average an arbitrary strategy over a uniform common shift in $[-B,B]$ and a uniform permutation. In a simulation, replace its first observation by an independent uniform variable on $[-B,B]$, and reconstruct later observations recursively from that first value and the actual contrasts. The total variation cost is at most $(A+\mathbb E|Z|)/(2B)$ for a standard normal $Z$. Indeed condition on the original seed and every chronological reward noise. Only the distribution of the first value was translated, by the first arm mean relative to the common level plus its noise. Everything else can be reconstructed from that value and the contrasts computed from the same actions and noises. This argument compares whole adaptive histories by data processing. One can therefore approximate all the original uniform bounds by contrast policies, and randomizing the labels makes the risks constant on each orbit.

For clarity, the set of attainable vectors of permutation-averaged losses in the contrast experiment is compact and convex. Under the reference law of independent standard normal contrasts, for each action string record the conditional seed probability of following that string as a function of the preceding contrasts. Include the recommendation as one further action. These functions lie between zero and one. Summing over the next action recovers the prefix function independent of the latest contrast, with total initial mass one. These are weak-star closed constraints in a finite product of unit balls of $L^\infty$ on Gaussian product spaces. Indeed lifting a function to a space with one extra coordinate is weak-star continuous by integration in that coordinate. The constraints suffice by taking ratios on positive prefixes and arbitrary kernels elsewhere. Each risk is a continuous linear functional, since its likelihood on a fixed string is integrable. Weak-star compactness and convexity prove the claim. Thus the limit as $B\to\infty$ gives actual feasibility. This argument works for any finite list of losses, including expected loss itself. For an arbitrary family of profiles, finite feasibility implies simultaneous feasibility by the finite intersection property on this same compact strategy space. Null sets do not cause a version problem since every fixed-string likelihood is absolutely continuous.

### 6.3. Exact scalar recursion and joint lower bounds

Take any finite list of coordinates $h=(p,s)$ and nonnegative weights $w_h$. Normalize them to sum to one if desired. The state is the count vector $N$ and the score $S=\sum u_t Z_t$. At count sum $n$ set
$$
F_n(N,S)=\min_a\sum_{h=(p,s)}
\frac{w_h}{|\Theta_p|}\sum_{\theta\in\Theta_p}
\ell_{p,s}(\theta,a)
\exp\!\left(\theta^\top S-\tfrac12\theta^\top
[\operatorname{diag}N-NN^\top/n]\theta\right).
\tag{34}
$$
At count sum $t-1$ work backward by
$$
F_{t-1}(N,S)=
\min_a\int_{\mathbb R} F_t(N+e_a,S+u_t(a,N)z)\,\varphi(z)\,dz,
\tag{35}
$$
where $\varphi$ is the standard normal density and the initial transition has $u_1=0$. There are no estimates of the common shift in this recursion.

By (32)–(33), the exponential in (34) is the exact history likelihood relative to the reference contrasts. In particular the control probabilities cancel for a fixed policy. Under the reference, the next transition uses a fresh standard normal. Backward induction proves that $F_0(0,0)$ equals the minimum of the weighted average losses, and symmetrizing a minimizing policy attains the corresponding weighted orbit value. Every other policy has weighted orbit losses at least this large by §6.2. The minima admit measurable selectors by choosing the first minimizer among finitely many actions. The functions are measurable by integration, with finite expectations bounded by the sums of likelihoods times the weights.

A vector $r$ of proposed upper bounds is feasible exactly when
$$
\sum_h w_h r_h\ge F_0(0,0)\qquad\text{for every }w_h\ge0 .
\tag{36}
$$
This follows by separation of the compact convex loss set plus the nonnegative orthant. Thus the lower and upper tests agree even when the coordinates have different optimizers. The origin of the weights in (34) is a supporting inequality for frequentist performance. No distribution on the unknown common level or profiles is required of the user.

### 6.4. A finite relative approximation

A numerical scheme with a small absolute error can lose all the information in a comparison of rare events. The next construction controls the multiplicative error instead. Drop identically zero coordinates. Assume $n\ge1$ and $A\ge0$ bounds all gaps in the list. Under the null the average probability of loss for a nontrivial threshold, weighting label permutations uniformly, is at least $1/k$. For every fixed permutation the null-to-true likelihood ratio has second moment under the true law at most $e^{nA^2}$, by iterating the conditional Gaussian second moment and $|\theta^\top u_t|\le A$. Cauchy–Schwarz on the joint space with that uniform label gives the following floor for *every* symmetrized policy and coordinate:
$$
p_0=k^{-2}e^{-nA^2}.
\tag{37}
$$

Let $\eta=\epsilon/100$. Truncate to $|Z_t|\le T_0$ at each step where
$$
T_0\ge A+\sqrt{2\log(2n/(\eta p_0))}.
$$
The probability of ever leaving is at most $\eta p_0$ under every parameter. Use any common action rule on exit. Round $Z_t/\sqrt{t(t-1)}$ to the nearest multiple of a positive rational $h_0\le\eta/[n^2(1+A)]$. For example take $h_0$ equal to that bound for rational inputs. The score update adds an integer multiple of $h_0$ in every coordinate because the numerator of $u_t$ is integral. Each update changes the log likelihood relative to the unrounded version by at most $t A h_0$, so the total log error is at most $\eta$. The quadratic term in (34) is unchanged.

Use a flow linear program on the states $(t,N,\widehat S)$ reachable before exit. Each state splits its incoming probability among actions, and each action sends its mass to the next states with the **reference** probabilities of the rounding cells. These transitions may lose the exit probability. At the terminal states split the mass among recommendations and evaluate every linear loss as in (34) with the rounded score and without minimizing over recommendations. Write $z_h$ for these outputs and $R_h$ for actual averaged risks. For any original contrast policy its state-action flows under the reference give feasible variables. The next rounded contrast is independent of all past observations under that reference. Conversely any feasible flows give a policy by normalizing state-action masses, rounding the actual observations as specified, and symmetrizing externally. In both directions
$$
e^{-\eta} z_h\le R_h\le e^\eta z_h+\eta p_0.
\tag{38}
$$
The floor (37) lets us absorb the additive error, so a single polyhedron of achievable bounds approximates the upper set in both directions. In particular a feasible policy for any list of targets can be replaced by a flow policy with each risk at most $1+\epsilon$ times its corresponding target. The same relative control applies to nonnegative combinations such as (31).

Here are details on size and finite precision. Use a rational $T_0$ of polynomial magnitude, for example an integer exceeding $A+2(n(1+A)^2+2k+2n/\eta)$. The number of cells per step is $O(1+T_0/h_0)$. The absolute value of each rounded score is at most $C n(T_0+1)$, and each count is at most $n$. Thus the number of states is at most
$$
(n+1)^{k+1}[1+C n(T_0+1)/h_0]^k.
$$
There are at most $k!$ permutations per listed profile. For the bit claim choose integer $T_0$ and rational $h_0$ as above. Nonempty cell lengths have polynomially bounded inverse log size: the endpoints are rational multiples of $\sqrt{t(t-1)}$ or the truncation endpoints. Equality is checked by squaring nonnegative quantities. If distinct, subtraction by conjugation and the bit lengths of the squared rationals give the bound. The normal density on the truncated interval is bounded below by $\varphi(T_0)$. Hence the positive cell probabilities admit relative error $O(\eta/n)$ using polynomially many bits and operations. For example integrate the Taylor polynomial of $\exp(-z^2/2)$ on each interval, choosing the degree a sufficiently large constant times $1+T_0^2$ plus the required bit precision, with the exponential-series remainder bound. Endpoints, square roots and the normalizing constant can be evaluated to the same precision plus polynomially many guard bits by elementary series and bisection. The full cells including the exit cell can alternatively be normalized after downward rounding of the retained masses, assigning the rest to exit. The nonzero terminal exponential factors have polynomially bounded log magnitude and are treated in the same way.

More precisely, keep each retained probability between $e^{-\eta/n}$ and one times its exact value and each positive terminal likelihood within $e^{\pm\eta}$. For an arbitrary history policy use the rounded reference cell probabilities with the **exact** conditional null within-cell distributions. Flow projection remains valid, and the weight of every retained cell path changes by a factor between $e^{-\eta}$ and one. Conversely, use the action kernels from the rational program on the exact observations. Thus (38) holds with $3\eta$ in the exponents and the same additive term. In both directions the multiplicative error is at most $e^{3\eta}/(1-\eta)$, whose square is smaller than $1+\epsilon$. This proves the claimed algorithmic statement by polynomial-time rational linear programming for fixed $k$. The program is large. The purpose of the relative guarantee is to distinguish the statistical question from the problem of designing a fast policy for thousands of arms.

## 7. A deterministic comparison for all tails

### 7.1. The game

Keep first a finite list of nontrivial threshold coordinates. A scenario $h$ now includes a particular permutation $\theta_h$ and its threshold, and $M$ counts scenarios. Give every permutation of a coordinate the same requested rate $r_h\ge0$. A recommendation is bad for $h$ if it incurs its threshold loss.

In an $m$-move perfect-information game the learner picks an arm $a_t$ and then the opponent supplies a real number $y_t$. After the last move the learner recommends a label. A learner strategy attains $r$ if on each play, for **each** scenario for which the recommendation is bad,
$$
C_h=\frac12\min_{\beta\in\mathbb R}
\sum_{t=1}^m (y_t-\beta-\theta_{h,a_t})^2\ \ge\ m r_h .
\tag{39}
$$
This defines $\mathcal G_m$. Equivalently, the opponent supplies a contrast $z_t$ after each move except the first. The running costs are
$$
C_h=\tfrac12\sum_{t=2}^m(z_t-\theta_h^\top u_t)^2.
\tag{40}
$$
Indeed $y_1$ can be fixed at zero in a successful raw strategy and the remaining $y_t$ reconstructed, or ignored by a contrast strategy. The identity is ordinary centering as in (33). For a bounded list it suffices to use $z_t\in[-A,A]$, since clipping can only reduce all costs and can be done internally by the learner.

For instance, one can compute the game margin by terminal reward
$$
\max_a\ \min_{h:\,a\ {\rm bad\ for}\ h}\big(C_h-m r_h\big).
$$
Work backward taking first a minimum over the next contrast for each chosen arm, then a maximum over the arm. The rate is feasible if and only if the initial margin is nonnegative. Each label is bad in some scenario by permutation symmetry. With accumulated costs as state, the value functions are continuous in those costs and rates by finite maxima and compact minima. Deterministic measurable optimal actions exist, using the least minimizing scalar or the first optimal label. In particular $\mathcal G_m$ is closed and downward closed in the nonnegative orthant. One can equally work with compact coordinate sets and continuous payoffs or use the finite tests below.

### 7.2. A quantitative limit without assuming convergence of designs

Define $\mathcal G$ as the closure of $\bigcup_{m\ge1}\mathcal G_m$. If $r\in\mathcal G_d$ for any $d$, repeating each learner move $b'$ times and returning the block average to the simulated learner yields $r\in\mathcal G_{b'd}$ by the sum of squares identity. Conversely let a learner be able to attain $r$ over $N$ moves. In an $m$-move game with $m>k$, simulate these $N$ moves on demand. Whenever a simulated arm has no remaining observations, play it once in the real game and fill a reserve of $b'=\lceil N/(m-k)\rceil$ identical observations of the value just supplied. The number of fills is at most $N/b'+k\le m$. Ignore unused real moves. For each $\beta,h$ the simulated sum of squares is at most $b'$ times the real one. This remains true after both infima over $\beta$. The real strategy attains $N r/(m b')$. In fact take $N=d(m-k)$ by repeating each of the original $d$ moves exactly $m-k$ times, so $b'=d$ and the factor is exactly $1-k/m$. Closedness gives (4), including the closure of the union. This also proves that $\mathcal G$ is the limit in the sense of these two-sided inclusions.

### 7.3. A single policy from game rates

Fix $0<\eta\le1/2$, $l_0=\lceil2/\eta\rceil$, and $m=n-k l_0>k$. Initialize an estimate $z_i$ by $l_0$ pulls of each arm. Run the raw-observation game learner for $(1-k/m)r\in\mathcal G_m$, where $r\in\mathcal G$. On every requested arm $i$, **give the game the current estimate** $z_i$. Pull the actual arm once and update
$$
z_i\leftarrow (1-\eta)z_i+\eta Y.
$$
Other coordinates are unchanged. Output the game's recommendation. Under any scenario with true means $\mu$, put $e_i=z_i-\mu_i$. On its error event (39) implies
$$
\tfrac12\sum_{t=1}^m e_{a_t,t}^2\ge (m-k)r_h ,
$$
where the errors use the estimates just before each update.

The following moment computation holds for any predictable arm choices. If $\xi$ is an independent standard normal and $e'=(1-\eta)e+\eta\xi$, completing the square in the density gives
$$
\mathbb E\exp\left(\frac{e^2}{2}+\frac{(e')^2}{2\eta}\right)
=(1-\eta)^{-1/2}\exp\left(\frac{e^2}{2\eta}\right).
\tag{41}
$$
Indeed the exponent on the left after subtracting $\xi^2/2$ is $e^2/(2\eta)-(1-\eta)(\xi-e)^2/2$. Multiply by the unchanged potentials of the other coordinates. Iterating, dropping the final potential which is at least one, and using
$\mathbb E\exp(\|e_{\rm init}\|^2/(2\eta))=(1-1/(l_0\eta))^{-k/2}\le2^{k/2}$
gives the simultaneous bounds
$$
R_h\le\min\left(1,2^{k/2}(1-\eta)^{-m/2}
e^{-(m-k)r_h}\right).
\tag{42}
$$
Here and below $R_h$ means the orbit risk of the corresponding coordinate. In particular, this construction does not estimate a posterior distribution on the scenarios. Each choice of $\eta$ gives *one* policy for all the requested rates.

### 7.4. A stochastic opponent

If $r\notin\mathcal G_n$, backward induction gives an opponent which forces every final action to be bad for some $h$ with $C_h<n r_h$. Simulate an arbitrary contrast policy. After it chooses its action, compute the opponent's contrast $z_t$ based on the actions and the previous **opponent** contrasts. Give the statistical policy $z_t+\xi_t$ with iid standard normal $\xi_t$. This defines an auxiliary law $Q$. The game property holds path by path for the resulting actions, including randomized choices. Under $Q$ the log likelihood of the contrast history relative to the actual law for scenario $h$ is
$$
C_h+\sum_{t=2}^n (z_t-\theta_h^\top u_t)\xi_t.
$$
The second term has the Gaussian exponential martingale bound with predictable variance sum $2C_h$. Thus for each $h$ of positive rate, the probability that $C_h<n r_h$ but that term exceeds $2\sqrt{n r_h\log(2M)}$ is at most $1/(2M)$. This follows by taking the fixed exponential tilt $\sqrt{\log(2M)/(n r_h)}$. A zero-rate coordinate cannot witness strict failure. With probability at least $1/2$ some bad scenario witnesses the failure with the likelihood bound. Pigeonholing and changing measure prove that for at least one coordinate
$$
R_h\ \ge\ (2M)^{-1}
\exp\!\left(-n r_h-2\sqrt{n r_h\log(2M)}\right),\qquad r_h>0 .
\tag{43}
$$
The contrast reduction in §6.2 transfers this obstruction to every policy. Indeed there exists a contrast policy with coordinate risks bounded above by the given policy's orbit risks.

Together (42)–(43) identify $\mathcal G$ exactly with the vectors attainable by a sequence of budget-dependent policies in the sense
$$
\liminf_{n\to\infty}-n^{-1}\log R_h\ge r_h
$$
for all coordinates. For sufficiency let $\eta$ tend to zero with $n\eta\to\infty$. For necessity, if $r$ lies outside the closed region, reduce every positive coordinate by the same small positive fraction while staying outside. Then (43) for the reduced rates contradicts the requested lower limits, using finiteness to take a recurring coordinate.

For an arbitrary list of orbits with the same $k$, simultaneous feasibility of the rates is equivalent to membership on every finite sublist. For each $n$ use (42) on every finite sublist with the same $\eta$ and apply the compactness argument of §6.2 to the resulting *bounds*. This provides one policy per $n$ for the entire collection. The same reasoning applies to feasibility of nonasymptotic envelopes. No boundedness over the whole collection is needed here.

For a single threshold on a profile, the maximal rate $v$ exists and is finite. Indeed playing all zeros in the game bounds it by $A^2/2$. Apply (43) just above $v$ and pass to the limit, using $M\le k!$. In (42) choose $\eta=\min(1/2,\sqrt{kv/n})$ for $v>0$. The exponent loss is at most
$$
C(kv/\eta+kv+k+n\eta)=O(\sqrt{knv}+kv+k).
$$
If there is no room for the initialization, the same lower bound on $-\log p_n$ holds trivially since then $nv\le (k l_0+k)v$. Use the trivial bound also for $v=0$. This proves (5). For a fixed finite list, (42) and (43) also compare the expected loss via (31) with arbitrary weighted requirements on its tails.

## 8. Explicit laws and conflicting thresholds

**Two arms.** The optimal tail at any threshold from zero up to but excluding the positive gap $\Delta$ is exactly
$$
\Phi\!\left(-\Delta\sqrt{\lfloor n/2\rfloor\lceil n/2\rceil/n}\right).
\tag{44}
$$
Balance the two counts and compare means, guessing fairly at $n=1$. For the converse use the contrast reduction for the two possible orderings. Their drift vectors in (32) are opposite. Writing one drift as $m_t$, its accumulated squared magnitude is $\Delta^2 N_1 N_2/n$ by (33), bounded by the expression under the square in (44). These two experiments are simulable from a Brownian motion of drift $+1$ or $-1$ up to that deterministic bound. For each step use an increment of length $m_t^2$ divided by $m_t$, or independent noise for $m_t=0$. Predictable increments of these lengths give exactly the specified conditional laws. The endpoint is sufficient since the Brownian bridge has the same conditional law for either drift. The equal-prior Gaussian testing lower bound gives (44). The simple regret value is $\Delta$ times (44).

**Three arms and two pulls.** Take gaps $(0,a,2a)$ with $a>0$. Two distinct pulls give the contrast of the sampled arms. Repeating the first arm gives only noise, which can be simulated without any information, so a fixed pair with a random permutation is optimal as an experiment. At zero difference the ordered assignments with separation $a$ and $2a$ have likelihoods proportional to $u=e^{-a^2/4}$ and $v=e^{-a^2}$, respectively. For each sampled label the posterior weights of being best and being worst are both $u+v$, before dividing by the total weight. For the unsampled label both weights are $2u$. These follow by enumerating the six equally likely assignments. By continuity, near zero the unique maximizer of best probability is the unsampled arm, and it is strictly inferior for avoiding the worst arm. This is a positive-probability set. No randomized terminal rule in this experiment can minimize both tail risks. By (36) the obstruction holds among unrestricted policies on the orbit, since a policy achieving both individual minima would also minimize their average. For mean loss the conditional choice is made by the posterior mean rank. Taking coordinate minima independently can therefore give spurious predictions about attainable laws.

**An exponential loss in the maximum-gap reduction.** For budget $n$ take $(0,e^{-n},1)$. The minimax probability of missing the best is at least $(1-o(1))/2$ by swapping the top pair and using KL at most $ne^{-2n}/2$ for the entire adaptive experiment. Yet sampling as equally as possible and recommending the empirical winner has expected loss at most $e^{-n}+\exp(-\lfloor n/3\rfloor/4)$ by comparing the worst to the best. The expected loss is itself at least $e^{-n}$ times the minimax probability of error when optimized, and (34)–(36) give its exact finite value. The profile here varies with $n$. For a single fixed unique-best profile the ratio in the crude reduction is bounded by the largest gap divided by the smallest positive gap.

## 9. The exact price of an unknown sampling design

Here we specialize the simultaneous exponent question to a scalar loss at every unique-best Gaussian instance, allowing arbitrary real means. We will calculate two optimal prices at every finite arm count. A change-of-measure argument with **unequal** competing gaps gives the recursion. A sampling rule which can return to a previously excluded label attains it. The rule uses empirical ranks. The proof uses a separate accounting of how many observations can be charged to each comparison.

### 9.1. Two benchmarks

For a unique-best instance with positive gaps $\Delta$ define
$$
F_{\rm s}(\Delta)=
\max_{w\in\mathcal P_{k-1}}\min_{i\ne *}
\frac{w_* w_i}{w_*+w_i}\frac{\Delta_i^2}{2},\qquad
F_{\rm h}(\Delta)=\frac{1}{2\sum_{i\ne *}\Delta_i^{-2}} .
\tag{45}
$$
A pair with zero weight on either arm gives zero, and $\mathcal P_{k-1}$ is the probability simplex. The first benchmark is the optimal static error exponent with empirical recommendation. The second just fixes the conventional inverse-squared-gap normalization up to a factor of two. Write $F$ for either choice. Let
$$
P_k(F)=\inf_{\mathcal A}\sup_\mu
\frac{F(\Delta(\mu))}{\liminf_{n\to\infty}-n^{-1}\log\mathbb P_\mu^{\mathcal A}(\text{error})}
$$
where the infimum uses consistent sequences of budget-dependent policies, and a zero denominator gives infinity. At a fixed unique-best instance the simple-regret exponent is the same. In the notation with $H=\sum\Delta_i^{-2}$, the optimal worst-case pointwise lower exponent multiplied by $H$ is $1/(2P_k(F_{\rm h}))$. Any sequence with strictly positive such guarantee is consistent. This does not interchange the worst instance and the budget limit.

For $d$ challengers set
$$
\begin{split}
\mathcal C_d &= \{g\in(0,\infty)^d:2F(g)\ge1\},\\
c_d&=(1+\sqrt d)^2\ \text{for }F_{\rm s},\qquad c_d=d\ \text{for }F_{\rm h},\\
D_d(v,t)&=\min_{g\in\mathcal C_d,\ y\in\mathbb R}
\left[t y^2+\sum_{i=1}^d v_i(g_i-y)^2\right]\qquad(v_i,t>0).
\end{split}
\tag{46}
$$
Use $q_1=q_2=2/c_1$. In order for $d=2,\ldots,k-1$ define $q_{d+1}$ by the scalar equation
$$
D_d((q_1,\ldots,q_d),q_{d+1})=1 .
\tag{47}
$$

**Theorem 6 (exact price).** These equations are well defined, and for each of the two benchmarks
$$
P_k(F)=\sum_{j=1}^k q_j .
\tag{48}
$$
In particular
$$
P_3(F_{\rm s})=\frac{1+\sqrt 2}{2},\qquad
1/(2P_3(F_{\rm h}))=\frac7{64}.
$$
The price at any fixed $k$ is algebraic. Equation (47) requires only a monotone scalar search with an inner convex minimization. The proof supplies an attaining sequence of policies. Its leading allocation lengths depend on $k$ and the benchmark alone.

For the static price, [Goldberger](https://arxiv.org/pdf/2607.11635v1) established the impossibility of matching the oracle. [Dewasurendra, Theorems 4–7](https://andotheror.github.io/p/the-universal-price-of-best-arm-identification.pdf#page=4) gives a sharp value for fixed-weight batched elimination and a lower bound from a translated hierarchical family. At $k=3$ the latter already gives the number in (48). For the second benchmark, [Khair and Komiyama, Theorem 1](https://arxiv.org/pdf/2610.22051#page=5) give an information bound that is also sharp at three arms, and [Theorem 4 and Corollary 5](https://arxiv.org/pdf/2610.22051#page=7) give class optimality and an approximation ratio. The limiting game perspective is due to [Komiyama, Tsuchiya and Honda](https://arxiv.org/pdf/2206.04646v3#page=7). We evaluate the two unrestricted pointwise prices by allowing different displacements within each level of the hierarchical family and proving a matching comparison for the policy. Section 9 does not replace the finite-budget and threshold-specific conclusions in §§6–8.

### 9.2. Geometry and existence of the recursion

Both $\mathcal C_d$ are closed convex upper sets invariant under permutations. For the second benchmark use $\sum g_i^{-2}\le1$. For the first, membership means that for some strictly positive vector $w$ of unit sum,
$$
g_i\ge\sqrt{w_0^{-1}+w_i^{-1}}\qquad(1\le i\le d).
$$
The right side is convex by writing it as the norm of two positive convex functions. Closedness follows by compactness of the simplex, since bounded gaps keep the weights away from zero. Restricting a feasible gap vector to fewer challengers leaves a feasible vector in the smaller dimension, by redistributing the unused weights. By convexity and symmetry, its average gap in dimension $d$ is at least $\sqrt{c_d}$. Indeed for equal gaps the static optimum has equal challenger weights and winner weight $1/(1+\sqrt d)$ by (7), while for the second benchmark the assertion is immediate. In both models the constant vector $\sqrt{c_d}\mathbf1$ is on the boundary.

The positive quadratic in (46) is coercive and strictly convex in $(g,y)$. There is a unique minimizer, varying continuously in the positive weights by compactness of sublevel sets locally uniformly in the weights. The minimizing $y$ is the weighted mean $\sum v_i g_i/(t+\sum v_i)>0$. Consequently $D_d(v,t)$ increases strictly and continuously from zero as $t$ increases from zero. For fixed $v$,
$$
D_d(v,t)\ \ge\ \frac{c_d}{1/t+d^{-2}\sum_{i=1}^d 1/v_i}
\tag{49}
$$
by weighted Cauchy–Schwarz applied to $y+\sum_i(g_i-y)/d$. Taking $g_i=y=\sqrt{c_d}$ gives the opposite estimate $D_d(v,t)\le c_d t$, strictly for positive $t$ by decreasing $y$ slightly.

We claim by induction that the $q_j$ are strictly decreasing after the first two, and for $d\ge2$
$$
\frac1{c_d}< q_{d+1}\le\frac1{c_d-L_d},
\qquad L_d=\frac1{d^2}\sum_{i=1}^d \frac1{q_i}<c_d-c_{d-1}.
\tag{50}
$$
Given the last strict inequality, existence and the bounds follow by (49), the strict upper estimate, and continuity. For $F_{\rm h}$ the inductive bound on $L_d$ is $(1+\sum_{i=2}^{d-1} i)/d^2<1$. For $F_{\rm s}$ use
$$
L_d\le U_d=\frac{4+\sum_{i=2}^{d-1} c_i}{d^2}.
$$
For $d=2$ this is one. For $d\ge3$ it is at most
$\tfrac12+1/(2d)+4/(3\sqrt d)$
by summing $c_i=i+1+2\sqrt i$ over $1\le i<d$ and bounding the square-root sum by an integral. This is smaller than $1+1/\sqrt d<c_d-c_{d-1}$. Thus $q_{d+1}<1/c_{d-1}\le q_d$. The base $D_1(q_1,q_2)=1$ follows from the two equal weights. For $d=2$, (49) is exact at equal $v_i$ by symmetry. These first two steps give the two stated three-arm values. Finally (46)–(47) are definable over the real closed field with rational constants. Uniqueness at each step proves algebraicity.

### 9.3. The supporting direction

Fix $d\ge1$, $v_i=q_i$ and $t=q_{d+1}$. Let $(g,y)$ be the minimizer, and set
$$
b_i=\frac{q_i(g_i-y)}{ty}.
$$
Then $b$ is a positive probability vector. Its sum is one by the equation for $y$. First-order optimality gives for every $z\in\mathcal C_d$
$$
b\cdot z\ge b\cdot g,\qquad
g_i=y(1+tb_i/q_i),\qquad
(b\cdot g)^2=\frac1t+\sum_i\frac{b_i^2}{q_i} .
\tag{51}
$$
The last equation follows since $1=t^2 y^2(1/t+\sum b_i^2/q_i)$ by (46) and (47). The supporting vector is nonnegative because the set is upward closed. It is nonzero and the optimum is on the smooth boundary. To see strict positivity and determine the direction, for $F_{\rm h}$ use the normal with entries proportional to $g_i^{-3}$. For $F_{\rm s}$ differentiate $1/(2F_{\rm s}(g))$ from (7) at the optimum in $x$. The $x$ derivative vanishes, the optimizer is smooth by its defining equation, and the negative gradient has entries proportional to
$$
g_i^{-3}(1+a_i)^2,\qquad a_i=\frac{g_i^{-2}}{x-g_i^{-2}} .
$$
These positive coordinates must be proportional to $b$ by the tangent space condition. For either benchmark $b_i$ decreases strictly with increasing $g_i$ at fixed $x$. In conjunction with (51) this proves that $g_1\le\cdots\le g_d$ and $b_1\ge\cdots\ge b_d$, with equality of gaps and weights for equal $q_i$. For example $q_i\ge q_j$ and $g_i>g_j$ would imply $b_i<b_j$ and hence $g_i<g_j$.

The following quantitative fact will ensure that one winner pull can pay for several adjustments to the comparison. With $l=\min_i b_i$,
$$
\sum_i b_i^2\le 2l-l^2.
\tag{52}
$$
Here are details, including the small dimensions. It suffices to prove $B=b_1\le(2-l)l$ since $\sum b_i=1$. This is immediate when $d\le2$. For larger $d$, $b_1=b_2$ and in the static case $a_1=a_2\le1/\sqrt2$ by the design equation. At fixed $x$ the absolute logarithmic derivative of $s^{-3}(1+1/(xs^2-1))^2$ with respect to $s$ on $[g_1,g_d]$ is at most $3+4a_1<6$. Thus
$$
\frac{B}{l}\le\left(\frac{g_d}{g_1}\right)^\nu,\quad
\frac{g_d}{g_1}=\frac{1+tl/q_d}{1+tB/q_1}\le1+l,\qquad
\nu=6\ \text{or}\ 3
$$
for the static or inverse-squared-gap benchmark respectively. For $d\ge10$, $(1+1/10)^6<1.9$ suffices.

Suppose $B>(2-l)l$ for $3\le d\le9$. Then $B>(5/3)l$ and $1\ge 2B+(d-2)l$, so $l\le z_d=3/(3d+4)$. In the inverse-squared-gap case $(1+z_d)^3<2-z_d$ for $d\ge4$. At $d=3$, $t/q_3\le (3-1/3)^{-1}\cdot 2=3/4$ by (50), so $(1+3z_3/4)^3<2-z_3$ suffices. In the static case,
$$
g_d/g_1-1 \le \frac{z_d(c_{d-1}-2(2-z_d))}{c_d-U_d}.
$$
This follows by subtracting one, bounding the denominator below by one, and using $1/q_1=2$. For $d=3,\ldots,9$ the displayed upper bounds are respectively less than
$$
0.084,\quad 0.092,\quad 0.090,\quad 0.085,\quad 0.080,\quad 0.075,\quad 0.070 .
$$
For example these rational bounds follow by bracketing each $\sqrt i$ between $\lfloor10^5\sqrt i\rfloor/10^5$ and that number plus $10^{-5}$, using upper endpoints in $U_d,c_{d-1}$ and lower endpoints in $c_d$. Since $1.092^6<2-3/13$, this contradicts $B/l>2-l$. This proves (52).

### 9.4. Why no policy can beat the recursion

Let $P<\infty$ be the worst ratio for a consistent policy sequence. Fix a baseline with label 1 best. Take any limit point $w$ of $P$ times its vectors of expected sample proportions. For every alternative $\lambda$ with a different unique winner,
$$
\sum_i w_i(\mu_i-\lambda_i)^2\ge2F(\Delta(\lambda)).
\tag{53}
$$
Indeed the Gaussian KL of the experiment is the sum of expected counts times squared displacements divided by two. Apply data processing on recommending label 1, whose baseline probability tends to one and whose alternative probability is bounded by the error probability. Divide by the budget. The same subsequence works for all fixed alternatives, since the bound uses a lower limit. If the ratio could vanish, one could use any positive upper bound on it in this argument.

Take baselines $0,-1,-M^3,-M^4,\ldots,-M^k$ in label order, and pass to a further limit of these vectors $w$ as $M\to\infty$. For each $p=d+1$ let $a=M^{p+1/2}$ and take alternatives with mean $ay$ at $p$, means $a(y-g_i)$ at $i<p$, leaving labels $i>p$ at baseline. Here $g,y$ are the minimizers of §9.3 at this $d$. Label $p$ wins. After scaling by $a$, earlier baseline means vanish, later alternative gaps diverge and $2F$ of the scaled gaps tends to one. For $F_{\rm s}$ give the later labels vanishing shares whose products with their squared scaled gaps diverge, and use the optimal restricted design on the remaining share. The other inequality follows by restriction. For $F_{\rm h}$ the claim follows directly.

Dividing (53) by $a^2$ gives
$$
w_p y^2+\sum_{i<p} w_i(g_i-y)^2\ge1.
$$
These are simultaneous constraints on one limiting vector of total $P$. Subtract equality at $q$ and divide by $y^2$. The coefficients of $w_i-q_i$ in this inequality are $(g_i/y-1)^2$ for $i<p$ and one at $p$. They are nondecreasing, between zero and one by (51) and $q_i\ge t$. For $p=2$ both equal one. Thus $\sum_{i\le p}(w_i-q_i)\ge0$ by induction. Indeed if the coefficients are $\alpha_i$ and $S_j=\sum_{i\le j}(w_i-q_i)$, the inequality reads
$$
S_p-\sum_{j<p}(\alpha_{j+1}-\alpha_j)S_j\ge0 .
$$
This proves the lower bound. Equal displacements for all earlier labels generally do not give these supporting inequalities once the earlier weights differ.

### 9.5. The sampling rule and the active labels

We first reason deterministically about a game with $n$ scalar observations. Put $P=\sum_{j\le k}q_j$, $N=(n-k)/P>0$ and $u_j=\lceil Nq_j\rceil$. Take $n$ large enough that $u_k\ge1$. Write $T=u_2=u_1$. In round $s=0,\ldots,T-1$ select the set $S_s$ of the
$$
r_s=|\{j:u_j>s\}|
$$
largest empirical means at the start of the round and request one scalar from each, with no change in the set during that round. Initially select all labels, and break ties in fixed order. Return the largest terminal empirical mean. The cost $\sum_j u_j$ is at most $n$. Ignore leftover observations. The statistical implementation by batches is specified in §9.9.

Fix a path returning label $o$ different from the true winner $*$. Denote by $n_i(s)$ the count before round $s$ and by $m_i(s)$ the corresponding empirical mean. Scan rounds in reverse, starting with $A_T=\{*,o\}$. If $S_s$ and $A_{s+1}$ are nested in either order set $A_s=A_{s+1}$. Otherwise put $A_s=A_{s+1}\cup S_s$ and call the round an expansion. Put $p=|A_0|$, $d=p-1$, $u=u_p$. There are at most $p-2$ expansions. At every expansion $r_s<p$, since there is at least one label in $A_{s+1}$ outside $S_s$. For $s<u$ one has $r_s\ge p$, so no expansion occurs and $S_s$ contains $A_0$. Thus the $p$ labels all have count $u$ at time $u$. If $p=2$ this covers every round.

For the rest of the proof use just the $d$ labels in $A_0$ other than the winner as competitors. Relabel them arbitrarily by $1,\ldots,d$. For $u\le s<T$, $r_s\le d$. Choose a virtual set of $r_s$ of these competitors containing **all** the sampled competitors in $A_{s+1}$. Fill unused places arbitrarily. This choice uses no weights. Start each virtual count at $u$ and add one for every membership in a virtual set. Write $L_i$ for the terminal virtual counts. At each round, for a competitor still in $A_{s+1}$, its virtual pre-count is at least its actual pre-count. It was active in every earlier round, hence every one of its earlier pulls counted virtually too.

The vector $L$ is a convex combination of permutations of $(u_1,\ldots,u_d)$. Here is a proof. The sum of any $j$ coordinates is at most $ju+\sum_{s=u}^{T-1}\min(j,r_s)=\sum_{i\le j}u_i$, with equality for $j=d$. Against any linear functional, sort its coefficients decreasingly and sum by parts. These bounds show its value on $L$ is no larger than the maximum over the permutations. Separation gives the claimed convex combination. This argument also covers $p=2$.

Use that combination to average the same permutations of the direction $b$ from §9.3. Denote the resulting direction by $B$, and write $l=\min_i b_i$. By (51)–(52), convexity of $(w,x)\mapsto w^2/x$ for $x>0$, and $u_i\ge Nq_i$,
$$
\begin{aligned}
&B_i\ge l,\qquad \sum_i B_i=1,\qquad \sum_i B_i^2\le2l-l^2,\\
&B\cdot z\ge b\cdot g\quad(z\in\mathcal C_d),\qquad
\frac1u+\sum_i\frac{B_i^2}{L_i}
\le\frac1N\left(\frac1{q_p}+\sum_i\frac{b_i^2}{q_i}\right)=\frac{(b\cdot g)^2}{N}.
\end{aligned}
\tag{54}
$$
The last two conclusions hold together. Averaging squared coefficients with fixed denominators instead would forfeit this property.

### 9.6. Routing comparisons forward

Give every competitor its initial mass $B_i$ and give the winner signed mass $-1$. At time $s$ denote the signed masses by $D_i(s)$, starting at $s=u$. The sum of masses stays zero. The winner has mass $-R_s$, where $l\le R_s\le1$. Every competitor in $A_s$ has mass at least $B_i$, and every other competitor has zero. Maintain these properties as follows.

* When $A_s\subseteq S_s$, change nothing. Then $A_s=A_{s+1}$. Call this a full round.
* Otherwise choose a recipient in $A_s\setminus S_s$, taking the winner if available. Each sampled active competitor sends to it all mass above $B_i$ if remaining in $A_{s+1}$, and all its mass if leaving. Inactive competitors and all unsampled donors send nothing.

Every recipient remains in $A_{s+1}$ because labels leaving the set belong to $S_s$. In a nonfull round the sampled competitors therefore finish the transfer with mass either zero or their initial mass. The magnitude $R_s$ is nonincreasing and always at least $B_o\ge l$ because $o$ remains active. At final time $T$, send all remaining competitor mass from $o$ to the winner, obtaining zero signed masses at $T+1$.

Every transfer compares a donor of at least as large an empirical mean as the recipient, using the **pre-round** counts or the terminal comparison. Thus, with $a_{i,s}=D_i(s)-D_i(s+1)$ and using all $p$ labels,
$$
0\le\sum_i\sum_{s=u}^T a_{i,s}m_i(s).
$$
The coefficients on each tape sum to $D_i(u)$. Consequently the contribution of the true means is $-B\cdot\Delta_{\rm sub}$, where $\Delta_{\rm sub}$ denotes the $d$ selected gaps. A linear functional of the centered observations is at least $B\cdot\Delta_{\rm sub}$. Its coefficients may depend on the entire path. We use a deterministic squared-norm bound followed by Cauchy–Schwarz. We do not condition the Gaussian law on the selected coefficients.

### 9.7. Exact squared norm with signed coefficients

On one tape let $e_t$ be the vector with its first $t$ entries $1/t$ and the others zero. For any coefficients $c_t$ at counts $u\le t\le T$, write $C=\sum_t c_t$ and $H_v=\sum_{t>v}c_t$. Then
$$
\left\|\sum_t c_t e_t\right\|^2
=\frac{C^2}{u}-\sum_{v=u}^{T-1}\delta_v(2C H_v-H_v^2),
\qquad
\delta_v=\frac1v-\frac1{v+1}.
\tag{55}
$$
Indeed the coefficient of $c_t c_j$ in the double sum is $1/\max(t,j)$. Subtract from $1/u$ the $\delta_v$ for which **at least one** of $t,j$ exceeds $v$. The contribution removed at $v$ is $\delta_v[C^2-(C-H_v)^2]$. Counting only pairs with both indices above $v$ would instead remove $\delta_v H_v^2$, which is incorrect. For example the norm squared of $e_1+e_2$ is $5/2$, and for $e_1-e_2$ it is $1/2$. The signed cross term matters in both directions.

Use (55) on label $i$ after grouping $a_{i,s}$ at equal counts. When a pull in round $s$ increments count $v$ to $v+1$, the coefficients for counts strictly above $v$ sum to $D_i(s+1)$, by telescoping all later transfers. Thus from the initial total $(1+\sum_i B_i^2)/u$ (the sum here is over competitors) we subtract the following amounts at each actual pull, using the pre-count $v$:
$$
\begin{array}{ll}
\delta_v R_{s+1}(2-R_{s+1}) &\text{on the winner},\\[2mm]
\delta_v[B_i^2-(D_i(s+1)-B_i)^2] &\text{on competitor }i.
\end{array}
\tag{56}
$$
Negative amounts increase the variance. In particular a large mass held by one competitor cannot be ignored.

### 9.8. Paying for the negative terms

The goal is to cover the virtual decreases $B_i^2\delta_w$ for every virtual increment of competitor $i$ at virtual count $w$. They sum to $\sum_i B_i^2(1/u-1/L_i)$.

For a sampled competitor still active after the round, its positive term $\delta_v B_i^2$ covers this virtual decrease since $w\ge v$. Its penalty is zero except in a full round. Sampled competitors that have left or are leaving have $D_i(s+1)=0$, contributing zero overall. Thus two obligations remain. We must cover the penalties in the full rounds and all extra virtual increments, those assigned without a sampled, continuing competitor.

In an expansion charge all extra virtual increments to an allowance of $1/u^2$ per expansion, sufficient by $\sum B_i^2\le1$. In every ordinary round with extra increments the winner was sampled. Indeed if the winner was omitted, nesting gives $S_s\subseteq A_{s+1}$ and all $r_s$ sampled competitors continue, leaving no extra increments. Full rounds also sample the winner.

Index actual winner pulls after the initial $u$ rounds by $j=1,2,\ldots$. Pull $j$ has pre-count $v_j=u+j-1$. Write $R$ for its post-transfer magnitude. Its decrease in (56) pays for both of the following.

1. For each competitor separately take its $j$th extra virtual increment outside expansions if present. The virtual count just before this increment is at least $v_j$. The sum of costs over those labels is at most $\delta_{v_j}\sum_i B_i^2$.
2. Take the $j$th full round if present. It occurs no earlier than the $j$th winner pull. All then-active competitors were active and sampled in each previous full round, so each pre-count is at least $v_j$. Let $R'$ be the winner magnitude there. Then $R'\le R$. The excess masses of the active competitors are nonnegative and sum to $R'-\sum_{\rm active}B_i\le R-l$, since $o$ is active. Thus their total penalty is at most $\delta_{v_j}(R-l)^2$.

Both enumerations fit within the number of winner pulls. By (54),
$$
R(2-R)-(R-l)^2=2l-l^2+2(1-R)(R-l)\ge\sum_i B_i^2 .
$$
This proves that the two obligations together fit in the winner decrease at every index $j$. These pairings are by pull number, so lagging counts do not create an error. We have proved the following upper bound on the squared norm $V$ of the pathwise linear functional:
$$
V\le\frac1u+\sum_i\frac{B_i^2}{L_i}+\frac{p-2}{u^2}
\le\frac{(b\cdot g)^2}{N}+\frac{p-2}{N^2 q_p^2}.
\tag{57}
$$

### 9.9. From every error path to the optimal pointwise rate

For any true means $\mu$ on which the output is wrong, put $f=F(\Delta)>0$. By restriction to the selected competitors, $\Delta_{\rm sub}/\sqrt{2f}\in\mathcal C_d$. Thus $B\cdot\Delta_{\rm sub}\ge\sqrt{2f}(b\cdot g)$ by (54). Cauchy–Schwarz and (57) show that the raw game observations $Y_t$ necessarily satisfy
$$
\frac12\sum_{t=1}^n (Y_t-\mu_{a_t})^2
\ge\frac{N f}{1+C_k/N},\qquad
C_k=\max_{2\le p\le k}\frac{p-2}{q_p^2(b^{(p)}\cdot g^{(p)})^2}.
\tag{58}
$$
Here $b^{(p)},g^{(p)}$ are the stage-$p$ vectors of (51). This holds pathwise with the same bound for every instance, including every common shift. In particular the learner does not use the analysis weights.

For a statistical budget $m$ use $n=\lfloor\sqrt m\rfloor$ game observations. For each, sample the requested label $a_t$ for $h=\lfloor m/n\rfloor$ individual pulls and use the batch average as $Y_t$. Ignore leftovers. For small budgets not covered by this construction use any allocation. At a fixed instance, $\sqrt h(Y_t-\mu_{a_t})$ are independent standard normals, even with adaptive choices. For any $0<\eta<1$ the error probability is therefore bounded by
$$
\eta^{-n/2}\exp\left(-\frac{(1-\eta)hN f}{1+C_k/N}\right).
\tag{59}
$$
Indeed apply the chi-square moment generating function to (58), without any union over possible histories or transfers. Taking $\eta=m^{-1/4}$ yields pointwise lower exponent at least $f/P$ since $hn/m\to1$ and $N/n\to1/P$. This proves consistency and the upper bound in (48), completing Theorem 6. The growing batches are part of the statistical construction. We have not used a Gaussian probability conditional on an adaptive comparison tree, nor asserted the same exponent for playing the raw game directly on individual rewards.

Alternatively use the smoothing procedure of §7.3 with the raw game strategy of §9.5. Equation (58) already guarantees the required raw costs at every mean vector. This gives a second statistical implementation. Neither (59) nor that implementation by itself bounds the exponent uniformly over instances whose gaps shrink arbitrarily with $m$.

### 9.10. A finite-move check on the conclusion

Here is another way to bracket the result independently of the evaluation (46)–(48). Let $\beta_n$ be the largest nonnegative $\lambda$ for which an $n$-move raw game strategy guarantees, on every path and for every unique-best $\mu$ on which the announcement is wrong,
$$
\frac12\sum_{t=1}^n (Y_t-\mu_{a_t})^2\ge n\lambda F(\Delta).
$$
For $n>k$,
$$
\beta_n\le 1/P_k(F)\le \frac{n}{n-k}\,\beta_n .
\tag{60}
$$
For the right inequality use (58) at arbitrarily large horizons and the transfer of §7.2 with $n$ real moves. At a fixed finite horizon, the feasible set of unnormalized target vectors indexed by the instances is closed for pointwise convergence. At zero moves it is a finite union, over recommendations, of intersections of closed half-spaces. At each earlier stage take the finite union over actions of the intersection over real replies of the preimages under subtraction of that reply's cost vector. These translations are continuous. This proves closedness without a uniform bound on the means. It also proves that any failure of feasibility has a finite witness of at most $k^{n+1}$ instances. At the last decision select one refuting instance per action. Inductively select for each first action one refuting reply and a witness for the remaining moves, then take the union.

The scalar feasible set is bounded by considering a constant path and a finite list of permutations with different winners. It contains zero, so the largest value exists. For the left inequality repeat each action of a winning finite game in long batches, feeding back averages. The argument of (59) with fixed $n$ gives pointwise exponent at least $\beta_n F$ at every instance. Such a winning strategy may be chosen measurable. Its existence is a formula over the real closed field with successive quantifiers over actions and observations, then a terminal recommendation and all real mean vectors. Both benchmarks are semialgebraic by (45). By quantifier elimination choose the first winning action at each history. The right inequality guarantees positivity for $n>k$. This proves (60).

The scalar comparison studied in this section does not determine all the finite-budget probabilities. For a given list of profiles and desired error thresholds one can instead use (34)–(38), which keep the entire set of constraints on the recommendation.
