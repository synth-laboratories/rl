# The price of an approximate saddle point depends on the confidence level

## 1. A pointwise formula and a separation

In the model of [Maiti, §2](https://raw.githubusercontent.com/mlresearch/v291/main/assets/maiti25b/maiti25b.pdf#page=2), the matrix ranges over **all real matrices**. We use the two separate deviation tests in that question. There are two reasons why a pointwise sample complexity need not describe the cost of a single search procedure.

* The answer that is cheapest to certify can depend on the confidence level. We give a family on which no expression $H_1(A,\varepsilon)\log(1/\delta)+H_2(A,\varepsilon)$ with fixed nonnegative coefficients works up to polylogarithmic factors.
* Even at constant confidence, a procedure that does not know where to search can pay a polynomial factor over the pointwise infimum. This can happen on games with a unique strict pure saddle point.

We replace the proposed formula by a minimization **at the requested confidence**. We also give the exact leading constant at fixed dimensions, the worst-case rate on unrestricted matrices and an uncoupled identification procedure for the distinct strict pure problem of [§3, p. 4](https://raw.githubusercontent.com/mlresearch/v291/main/assets/maiti25b/maiti25b.pdf#page=4). Section 9 derives another sharp characteristic time for a learner that must be safe under noise but happens to receive deterministic observations.

### Convention

Write $K=n+m$, $P=nm$, $L=\log(1/\delta)$ and use $0<\varepsilon<1$. A query reveals its entry plus noise with conditional mean zero and conditional moment generating function at most $\exp(t^2/2)$ at each real $t$, given the history and chosen entry. Independent unit Gaussians are admissible. We count queries, with exact real arithmetic and no bound on computation. In particular a finite game or a regularized game can be solved during computation.

Let $T(A)$ be the infimum of expected stopping times at $A$ over procedures which are PAC on **every** matrix. One may take Gaussian expectations, or the infimum of the worst expected time over the admissible noise laws at $A$. Our bounds apply to both. An upper bound on the infimum may compare many universally correct procedures at $A$. It need not provide a single procedure achieving the comparison at all $A$. We explicitly distinguish such bounds. The Gaussian converse is not a lower bound under every fixed noise law.

The row player maximizes. For $z=(x,y)\in\Delta_n\times\Delta_m$ put $v=x^\top Ay$ and define
\[
 s_i=\varepsilon+v-(Ay)_i,\qquad t_j=\varepsilon+(x^\top A)_j-v .
\]
The valid answers have all slacks nonnegative. In the optimizations below require positive slacks. Let
\[
 \begin{split}
 D_A(z)&=\sum_i\frac{(1-x_i)^2}{s_i^2}
      +\sum_j\frac{(1-y_j)^2}{t_j^2},\\
 S(z)&=n|\operatorname{supp}y|+m|\operatorname{supp}x|
                  -|\operatorname{supp}x|\,|\operatorname{supp}y|,\\
 F_A(L)&=\inf_z\{S(z)+L D_A(z)\}.                                  \tag{1}
 \end{split}
\]
For $n=m=1$ set all costs to zero and output the unique pair. Otherwise $S$ counts the entries that occur with a nonzero coefficient in at least one deviation. Indeed the coefficient matrices of the gains are
\[
        c_i=(e_i-x)y^\top,\qquad c_{n+j}=x(y-e_j)^\top .
\]
Their union covers the columns of $y$'s support and the rows of $x$'s support, including when only one player has a choice. We use $s_\ell$ for the whole slack list when $\ell$ ranges over both players. The coefficient of a zero deviation vanishes, and its slack is $\varepsilon$.

**Theorem 1.** For $0<\delta\le 1/4$ and absolute positive constants $c,C$,
\[
 c\,\frac{F_A(L)}{\log(eK)}
     \ \le\ T(A)\ \le\ C F_A(L).        \tag{2}
\]
The denominator on the left can be omitted when $L\ge16\log(eK)$. In particular $T(A)=\Theta(F_A(L))$ when $L\ge16\log(eK)$. No gap, uniqueness or conditioning assumption enters this result. It estimates a pointwise infimum. The dependence on $L$ in (1) is explicit, with no powers of $L$ hidden in a logarithmic loss. We focus on high confidence. A positive rate for every $0<\delta<1$ would already fail for the two-arm problem when a uniform guess suffices.

The term $D$ uses the gaps of the **proposed** answer, which may differ substantially from the gaps of an exact equilibrium. At an exact equilibrium with supports of sizes $k,l$, off-support row terms are $(\varepsilon+\Delta_i)^{-2}$, and the on-support row sum is $(k-2+\|x\|_2^2)/\varepsilon^2$. The column expression is symmetric. A nearly singular equilibrium system does not require accurate recovery of its solution if another pair is easy to certify. The set of possible slack vectors, including the common bilinear payoff, is part of the optimization.

## 2. Pointwise upper bound

For a proposed answer and positive target slacks $b_\ell$ write $a_\ell=\|c_\ell\|_1$ for the sum of the absolute entries. For rows $a_i=2(1-x_i)$, and similarly for columns. Allocate to entry $e$ a fresh batch of
\[
 N_e=\left\lceil 8u \sum_\ell |c_{\ell e}|a_\ell/b_\ell^2\right\rceil
\]
observations. Use zero only for unused entries. Let $\widehat g_\ell$ be the linear gain estimate. Conditionally on the design, the subgaussian variance proxy is
\[
 \sum_{e:N_e>0} c_{\ell e}^2/N_e \le b_\ell^2/(8u).
\]
This follows by retaining that gain's summand in each denominator. It holds with dependent noise by iterating conditional moment bounds in the fixed batch order. Accept if all estimates are at most $\varepsilon-b_\ell/2$. The chance of accepting any fixed invalid pair is at most $e^{-u}$. If the true slacks are at least $b_\ell$ the rejection probability is at most $K e^{-u}$. The total batch has size at most $S+8u\sum_\ell a_\ell^2/b_\ell^2$. Rounding occurs once per entry, even if many gains use it.

A fallback takes $B=P\lceil 8\varepsilon^{-2}\log(4P/\delta)\rceil$ observations, equally split, and returns an exact equilibrium of the fitted matrix. The uniform entry error is at most $\varepsilon/2$ except with probability $\delta/2$, sufficient for the two gains. For each fixed proposal use $u=\log(2K(B+1)/\delta)$, try the test and on rejection use the fresh fallback. This proves a first upper bound with $L$ replaced by $O(L+\log(K/\varepsilon))$.

### Avoiding a confidence split over coordinates

Here is an improvement that works even for constant confidence. Fix a pair with strictly positive target slacks $b_\ell$. Omit zero gains. Each remaining gain is the sum of at most two linear forms. Use the following list.

* If $x_i>1/2$, use the row gain itself as a single form. Otherwise use $(Ay)_i$ and **one shared** $-v$ for all these light rows.
* If $y_j>1/2$, use the column gain itself. Otherwise use $-(x^\top A)_j$ and **one shared** $v$ for all these light columns.

For a form $f$ put $d_f$ equal to the smallest target slack among its users, and write $a_f$ for its coefficient norm in $\ell_1$. Supply a number $h_f$ for each form, with $\sum_{f\text{ used by }\ell}h_f\le\varepsilon-3b_\ell/4$. At the matrix of interest one can use the true form values with $b_\ell$ equal to the true slacks. All nonzero forms have positive norm.

Test forms in a fixed order. For one form draw fresh batches on attempts $p=1,2,\ldots,J$, with $J=\lceil\log_2(16K(B+1))\rceil$. Accept that form on the first attempt with estimate at most $h_f+d_f/8$. Otherwise stop testing at its cap and run the fresh fallback. If every form passes, return the pair. For coefficients $c_{fe}$ use
\[
 \left\lceil 512\log(8p^2/\delta)\,|c_{fe}|a_f/d_f^2\right\rceil
\]
observations per entry. As above, an error of $d_f/16$ in either direction has one-sided tail at most $\delta/(8p^2)$, conditionally on reaching that batch.

If the pair is invalid at the actual matrix, **one fixed form** has true value greater than $h_f+d_f/4$. Its chance to pass at some attempt is less than $\delta/2$. Thus the procedure is universally correct including fallback. At the matrix of interest, take $|h_f-f(A)|\le d_f/16$. Reaching attempt $p$ of any given form has probability at most $2^{1-p}$. There are at most $K+2$ forms so the expected fallback cost is at most one. The sum of the form support sizes is at most $6S$. Light row forms together use at most $S$, as do light column forms, and there are at most four further forms each using at most $S$. Moreover
\[
        \sum_f a_f^2/d_f^2\le 8\sum_\ell a_\ell^2/b_\ell^2 .
\]
Indeed each light gain has $a_\ell\ge1$, its individual form has norm one, and each shared form can be charged to a user of minimum $b_\ell$. Heavy gains retain their norms. Summing the geometric attempt tails proves expected cost $O(S+L\sum_\ell a_\ell^2/b_\ell^2)$. Taking the infimum with $b_\ell=s_\ell(A,z)$ proves the upper bound in (2). One can equally take rational strategies near the target within the same support, rational slightly smaller slacks and sufficiently close rational reference values. The available margin in the sum of the $h_f$'s ensures feasibility. This gives a countable library with no input containing $A$.

## 3. Two tests against arbitrary random answers

Fix a universally correct procedure, use unit Gaussian observations and let $T>0$ be any finite upper bound on its expected time at $A$. Write $\widehat z$ for the output. At a boundary answer extend $D$ to infinity when a slack is zero. There is no need to decide which answer the procedure favors.

### Large changes on unseen entries

Independently mark each entry with probability $\rho=\min\{1,1/(128T)\}$. Add independent centered Gaussian spikes of standard deviation $R$ to the marked entries of a test matrix. Any fixed answer with $S\ge1024T$ has at least one influential mark with probability at least $1-e^{-8}$ (probability one when $\rho=1$). Conditional on such marks and the test matrix, take a gain with nonzero coefficient on one of them. As $R$ grows its chance of exceeding $\varepsilon$ tends to $1/2$.

Whatever the test matrix, if a transcript never queries a mark then its probability on that event agrees with its probability under the spiked version. This follows by coupling up to the first marked query, including the procedure's randomness. Under $A$ the chance of querying any mark is at most $\rho T\le1/128$ by conditioning on the transcript without spikes. We will combine this test with a smaller perturbation that can be observed.

### A distribution on row and column changes

Let
\[
      B_0=2^{20}T\log(eK)/L .
\]
Draw $K$ independent changes
\[
       Z_\ell=\frac{16W_\ell}{\sqrt{B_0\max\{U_\ell,1/K\}}},
\]
where all $W_\ell$ are uniform on $[-1,1]$, all $U_\ell$ are uniform on $[0,1]$ and all draws are independent. Put $B_{ij}=A_{ij}+Z_i-Z_{n+j}$. An additive column change cancels in each row gain, and an additive row change cancels in each column gain.

Consider an answer valid at $A$ with $D_A\ge8B_0$. Write $d_\ell$ for the summands of $D_A$. Discard those below $B_0/K$. With probability at least $1-e^{-7}$ at least one retained index has $U_\ell\le\min(1,d_\ell/B_0)$. For infinite $d_\ell$ this condition is automatic. Choose the first qualifying index, using only the $U$'s. For a row, its gain changes by
\[
          (1-x_i) Z_i-\sum_{a\ne i}x_a Z_a ,
\]
and the column expression has the same form. Conditional on the $U$'s, the first term is uniform on an interval centered at zero of half-width at least $16s_i$ and strictly positive width. All the other terms, including any independent spikes, have a symmetric sum independent of that term. The probability of exceeding the slack is at least $15/32$, by symmetry and the density bound from the uniform term. This also holds at zero slack.

### Joint use

Suppose $F_A(L)>1024T+8B_0L$. Every valid output then meets one of the two large-cost conditions. Consider an augmented experiment recording the changes, the marks and the spikes independently of the transcript on $A$. Let $E$ be the event that no mark is queried and the answer is invalid for the spiked $B$. Conditioning on a valid output, using the preceding tests and then subtracting the unconditional probability of querying a mark gives
\[
  \liminf_{R\to\infty}\Pr_A(E)
   \ \ge\ (1-\delta)\min\{(1-e^{-8})/2,(1-e^{-7})15/32\}-1/128
   \ >\ 0.32 .
\]
Fatou's lemma suffices. In the comparison experiment the changes, marks and spikes have the same law but observations come from **unspiked** $B$. By the coupling on $E$ its probability there is at most $\delta$, conditionally on the alternatives.

The relative entropy from the first experiment to the second is at most
\[
 \frac12\mathbb E_A\sum_{ij}N_{ij}\mathbb E[(Z_i-Z_{n+j})^2]
       \ \le\ 256T\log(eK)/B_0=L/4096 .
\]
Here $N_{ij}$ counts queries. The stopped Gaussian likelihood identity follows by summing conditional relative entropies on truncated transcripts and taking the increasing limit, padding after stopping. The second-moment bound uses $\int_0^1 1/\max(u,1/K)\,du=1+\log K$. Data processing gives at least $L/1000$ for large $R$. For $L\le6$ use the binary bound $2(0.32-1/4)^2$, and for larger $L$ use $0.32L-\log 2$. This contradiction gives (2) after taking the infimum. It explains why the support count is needed even on matrices whose entries happen to be small.

### Removing the logarithm at high confidence

Let $L\ge16\log(eK)$. Applying the spikes alone with test matrix $A$ gives
\[
 \Pr_A(S\ge1024T)\le 2(\delta+1/128)/(1-e^{-8}).
\]
Also $\Pr_A(\tau>8T)\le1/8$. Write $M_\ell$ for the row or column count and put $b_\ell=M_\ell+32T/K$. On the short transcripts $\sum b_\ell\le48T$. If a valid answer there has $D_A>2^{14}T/L$, some $d_\ell>256 b_\ell/L$. Round $b_\ell$ up to $U$ in the list $32T\,2^j/K$, $0\le j\le\lceil\log_2(K+1)\rceil$. The matrix obtained by adding $\sqrt{L/(4U)}$ on this row, or subtracting it on this column, makes that answer invalid. This uses $U\le2b_\ell$.

For each of the fixed alternatives, the probability under $A$ of returning an invalid answer for it with $M_\ell\le U$ is at most $e^{-3L/8}$. Indeed use Cauchy–Schwarz under the alternative. The second moment of the likelihood ratio restricted to those paths is at most $e^{L/4}$ by the Gaussian exponential martingale (double the log-likelihood's stochastic coefficient, then use the count bound). The error under the alternative is at most $e^{-L}$. Union over the $K(1+\lceil\log_2(K+1)\rceil)$ alternatives costs less than $1/16$. Thus some valid answer has both small costs. This proves the remaining claim of Theorem 1.

## 4. A confidence-dependent switch in the best answer

Take $k\ge 2$, $n=k^2+1$, $m=k+1$, $\varepsilon=1/4$. Use labels starting at zero in the examples. Partition the $k^2$ nonzero rows into $k$ groups of size $k$, and let $g(i)$ be the group of row $i$. Set
\[
 A_{00}=0,\quad A_{0j}=1\ (j>0),\qquad
 A_{ij}=-1-k^2{\bf1}_{j=g(i)}\quad (i>0).
\]
The entry $(0,0)$ is a strict pure saddle. For every $L\ge1$,
\[
                   F_A(L)\asymp\min\{k^2L,\ k^3+kL\}.               \tag{3}
\]
The pure saddle proves the first upper bound. For the other take $x=e_0$, $y_0=7/8$, $y_j=1/(8k)$ for $j>0$. Each nonzero row has slack at least $k/8$, and column slacks are at least $1/8$. The test uses the whole matrix.

For the converse any valid pair has $-\varepsilon\le v\le\varepsilon$, by deviations to row and column zero. Also $(Ay)_0\le2\varepsilon$, so $y_0\ge1/2$. Each nonzero column has $1-y_j\ge1/2$ and slack at most $1+2\varepsilon$. This costs order $kL$ in all cases. If at least $k/2$ of the nonzero columns have positive mass, $S\ge nk/2$. Otherwise at least $k^2/2$ rows have payoff $-1$ against $y$. Their slacks are at most $1+2\varepsilon$ and at most one can have $x_i>1/2$. This proves (3).

For $L_0=16\log(eK/\varepsilon)$, $L_1=k$, $L_2=k^2$ and sufficiently large $k$, Theorem 1 gives orders $k^2\log k,k^3,k^3$. Suppose two nonnegative coefficients independent of confidence gave a two-sided comparison at all three points, with distortion at most $b$ in either direction. From the endpoints $H_2=O(bk^2\log k)$ and $H_1=O(bk)$. The middle requires $b^2=\Omega(k/\log k)$. In particular no fixed powers of logarithms of dimensions, matrix magnitude, reciprocal accuracy, or **of $L$** can repair the formula. Allowing arbitrary powers of $L$ itself to be hidden would make a claim about its leading dependence ambiguous.

## 5. Search can cost more than certification

### A hidden strict saddle

Fix $\varepsilon=1/4$, $\delta=1/8$, $n=m\ge 4$, $\eta=m^{-4}$. There is a hidden row $r$. Row $r$ has zero in column zero and $\eta$ elsewhere. Every other row has $-\eta$ in column zero and one entry $-16m$ in a uniformly random nonzero column, independently across these rows. Its other entries are zero. These are strict saddle games with equilibrium $(r,0)$. The true pair gives $S\le2m$ and $D=O(m)$, so every member has $T(A)=O(m)$.

Each valid output must locate the hidden row. Row $r$ gives payoff at least zero, hence $v\ge-\varepsilon$. The mean payoff against the nonzero columns is at most $\eta-16m(1-x_r)/(m-1)$. It is at least $v-\varepsilon$. Thus $x_r>1/2$.

First remove the $\eta$ terms. Use a null distribution with a large negative entry in **every** row. Let $r$ be uniform independently of that experiment. Removing the exceptional entry from row $r$ changes nothing until it is queried. In $t$ queries under the null, the expected number of distinct exceptional entries hit is at most $4t/(m-1)$. To see this, even reveal the hit indicators. While less than half the nonzero columns of a row have been tried and no hit has occurred, the next chance is at most $2/(m-1)$. At most $2t/(m-1)$ rows can use up half the columns. The bound applies with repetitions and arbitrary adaptive choices.

The probability of identifying $r$ by time $t$ in the deletion experiment is therefore at most $1/m+4t/(m(m-1))$. The first term bounds the null guess independently of $r$. Restoring the $\eta$ terms adds at most $\eta\sqrt t/2$ by the Gaussian entropy bound on $t$ observations and Pinsker's inequality, averaging over the same hidden matrices. With $t=\lfloor m(m-1)/32\rfloor$ a correct procedure must thus spend $\Omega(m^2)$ queries in expectation somewhere in the family. This rules out simultaneous pointwise optimality within polylogarithms, even at constant confidence.

### The unrestricted minimax rate

For $n,m\ge2$, $0<\delta\le1/4$ and $0<\varepsilon<1$, the worst-case expected cost of the best single procedure satisfies
\[
  c\left(P+\frac{K L}{\varepsilon^2}\right)
   \ \le\ \inf_{\mathcal A}\sup_A\mathbb E_A\tau_{\mathcal A}
   \ \le\ C\left(P+\frac{K(\log^2(eK)+L)}{\varepsilon^2}\right).   \tag{4}
\]
Here too the upper bound holds uniformly over the noise laws. The deletion argument works for $n$ rows and $m$ columns with $\eta=0$ and threshold $16m$. One may transpose and negate to ensure $n\ge m$. For $n\ge4$, take $\lfloor n(m-1)/32\rfloor$ and use the preceding bound. Bounded small sizes are covered by the next term. For that term use the zero matrix. On each row with $\Pr(x_i\le 3/4)\ge1/2$, raising that row alone by $5\varepsilon$ invalidates this event, so the expected row count is $\Omega(L/\varepsilon^2)$ by binary change of measure. At most one row is excluded. Lower columns in the same way, then add the two counts, each query counted twice.

For the upper bound, first find a pair with both gains at most $\varepsilon/4$ with probability at least $3/4$. Take one observation per entry to obtain a baseline $B$. Conditional on history before this training run,
\[
           \mathbb E\|A-B\|_\infty^2\le C\log(eP),
\]
where the norm is the largest absolute entry. This follows by integrating the subgaussian union bound. We use the two-step entropy update of [optimistic mirror descent](https://arxiv.org/abs/1208.3728) with an implicit prediction so that the size of $B$ incurs no penalty.

Let $w$ denote two auxiliary distributions, initially uniform, and use the sum of the two relative entropies as $\mathcal D(u,w)$. For a learning rate $\lambda>0$, set
\[
        P_w(g)=\arg\max_u\{\lambda\langle u,g\rangle-\mathcal D(u,w)\}.
\]
In each of $t$ steps choose $z=(x,y)=P_w(By,-B^\top x)$. Existence follows by continuity and Brouwer, or solve the entropically regularized saddle problem. The solution is unique by strict convexity and concavity. Form a vector $\widehat g$ with prediction $g=(By,-B^\top x)$ plus the following residuals. For each row sample a column with law $y$, query that entry and subtract its baseline. For each column sample a row with law $x$, query and use the negative residual. Use fresh draws, $K$ queries per step. Update $w^+=P_w(\widehat g)$.

For every comparator $u$,
\[
 \lambda\langle u-z,\widehat g\rangle
 \le \mathcal D(u,w)-\mathcal D(u,w^+)
     +\lambda^2\|\widehat g-g\|_\infty^2 .                       \tag{5}
\]
Indeed apply the entropy three-point identity for $w^+$ against $u$ and for $z$ against $w^+$. The remaining cross term is at most $\lambda\|w^+-z\|_1\|\widehat g-g\|_\infty$. The sum of the two relative entropies $\mathcal D(w^+,z)$ absorbs it using $\mathcal D(w^+,z)\ge\|w^+-z\|_1^2/4$ and completing the square. The other unused entropy term is nonnegative.

The expected squared residual maximum is $O(\log(eP))$ by the same union bound and the baseline bound. Conditional on $B$ and each past history, the coordinate errors in $\widehat g$ about $(Ay,-A^\top x)$ have mean zero and subgaussian proxy at most $1+\|A-B\|_\infty^2$, by the bounded difference of the residual means and the conditional noise bound. Hence the expected largest absolute coordinate of their sum is $O(\sqrt t\log(eK))$ by the exponential moment bound, first conditioning on $B$. The errors paired with the predictable $z$ have expectation zero. Summing (5) with $\lambda=t^{-1/2}$ and maximizing over $u$ gives expected duality gap of the **averaged distributions** at most $C\log(eK)/\sqrt t$. Here $\langle z,(Ay,-A^\top x)\rangle=0$ and the comparator maximization gives exactly the best row minus the best column. The gap dominates both gains. Markov's inequality gives the desired success for $t=\lceil C'\log^2(eK)/\varepsilon^2\rceil$.

Verify this output by the fresh test of §2 with every $b_\ell=\varepsilon/2$ and $u=\log(8K a^2/\delta)$ on attempt $a=1,2,\ldots$. Repeat training and testing on rejection. The probability of any false acceptance is at most $\delta$. Each attempt succeeds conditionally with probability at least $1/2$, and the extra $\log a$ in its cost is summable against that geometric tail. This proves (4). The familiar bound without $P$ needs a payoff restriction or a different observation model.

## 6. Exact leading constant at fixed accuracy

For a probability vector $w$ with strictly positive coordinates indexed by the $P$ entries, put
\[
 V_\ell(z,w)=\sum_e c_{\ell e}^2/w_e,\qquad
 r_A(z,w)=\min_{\ell:c_\ell\ne0}\frac{s_\ell(A,z)}{\sqrt{2 V_\ell(z,w)}},
 \quad R_A=\sup_{z,w} r_A(z,w),\quad \Gamma_A=R_A^{-2}.              \tag{6}
\]
Take every pair of strategies in the supremum. Continue to exclude the trivial game. The constant is finite and positive. Indeed the design proportional to the unrounded weights in §2, mixed with arbitrarily little uniform mass, gives $\Gamma_A\le8\inf_z D_A(z)$ over positive slacks. Conversely, in a row gain retain only terms on that row and use Cauchy–Schwarz to get $V_i\ge(1-x_i)^2/\sum_j w_{ij}$, with the analogous column bound. Summing the two resulting budget inequalities gives $\Gamma_A\ge\inf_z D_A(z)>0$. Positivity follows by taking a player with two or more actions and a coordinate of mass at most $1/2$, since the slacks are bounded at $A$. In particular $R_A\ge r_0=\varepsilon/\sqrt{8K}$ by an exact equilibrium.

**Theorem 2.** For fixed $n,m,\varepsilon$, with constants uniform over $A$ and for large $L$,
\[
 \Gamma_A L-O(\sqrt{L\log L})\le T(A)\le
 \Gamma_A L+O(L^{2/3}(\log L)^{1/3}).                             \tag{7}
\]
A single procedure, supplied dimensions and tolerance but no matrix data, attains the upper bound. This is compatible with §5 since the additive term may depend on dimensions. The formula uses each player's own regret tolerance.

### A finite covering converse

Put $G=8K/\varepsilon^2$, so $\Gamma_A\le G$. Use Gaussians. Up to $N=\lceil GL\rceil$ samples, except on a set of probability $O(L^{-2})$, each entry's cumulative noise at any prefix of length $j\le N$ is at most $\sqrt{8(j+1)\log L}$ in absolute value. Use independent pre-generated streams and a union bound. At a stopping transcript of length $t\le N$ equip displacements with the norm
\[
                 |h|_t^2=\sum_e(N_e+1)h_e^2 .
\]
On the preceding event, for **every** displacement the log likelihood ratio of $A$ to $A+h$ on that transcript is bounded above by
\[
                  |h|_t^2/2+|h|_t\sqrt{8P\log L}.                 \tag{8}
\]
This is the Gaussian density formula and Cauchy–Schwarz. The bound needs only the stopped coordinates, a transcript-measurable condition.

For any valid returned answer the distance to the nearest invalidating hyperplane is at most $\sqrt{2(t+P)/\Gamma_A}$ in this norm. In fact, for any nonzero gain the distance is $s_\ell/\sqrt{\sum_e c_{\ell e}^2/(N_e+1)}$. Apply (6) with $w_e=(N_e+1)/(t+P)$. This includes zero distances. Extend a nearest displacement along the weighted unit normal by two. Round in a **fixed** lattice of mesh $1/\sqrt{P(N+1)}$ in the cube of coordinate radii $\sqrt{2L}+4$. For $t+P\le\Gamma_A L$ the rounding costs at most one in the norm, so the resulting displacement strictly invalidates the answer. The number of lattice points is polynomial in $L$ at fixed dimensions and accuracy.

If $t+P\le\Gamma_A(L-C\sqrt{L\log L})$ for a large enough constant, the rounded displacement in (8) has log likelihood ratio at most $L-\sqrt{L\log L}$. Substitute $|h|_t\le\sqrt{2(L-C\sqrt{L\log L})}+3$ and take $C>10+8\sqrt P$. For each fixed lattice displacement the probability under $A$ of an invalid output for that alternative on the indicated likelihood event is at most $e^{-\sqrt{L\log L}}$, by PAC at the displaced matrix. Union over the lattice, adding the nominal failure and noise tail probabilities, bounds early termination by $O(L^{-2})$. This proves the lower bound in (7), including when the early stopping threshold is negative.

### A single procedure

For each design $r_A(z,w)$ is $1/\sqrt2$-Lipschitz in $A$ in maximum entry norm, since $\sqrt{V_\ell}\ge\|c_\ell\|_1$. So is $R_A$. For fixed positive $w$ a vanishing coefficient has slack tending to $\varepsilon$ and drops out of the minimum continuously. Consequently countable rational pairs and designs suffice for the supremum and measurable approximate selection. Alternatively use real polynomial feasibility for the inequalities $s_\ell\ge0$, $s_\ell^2\ge2r^2 V_\ell$ with $w>0$ and bisect on the rate, starting with lower endpoint zero and doubling the upper endpoint from one until infeasible. We study statistical cost.

Take $b=\lceil L^{2/3}(\log L)^{1/3}\rceil$ pilot observations per entry and form $\bar A$. Let $\xi=\sqrt{8\log L/b}$. The max error is at most $\xi$ except with probability $O(L^{-4})$. Select $z,w$ with $r_{\bar A}(z,w)>R_{\bar A}-\xi$. Set $r=r_{\bar A}(z,w)-\xi$. On pilot success $r_A(z,w)\ge r\ge R_A-3\xi$. Even on failure $r\ge r_0-2\xi\ge r_0/2$ for sufficiently large $L$, since $\bar A$ is itself a real matrix. Use fresh counts $\lceil t w_e\rceil$ with
\[
 t=\frac{(\sqrt{\log(2K/\delta)}+\sqrt{4\log L})^2}{r^2}.
\]
Accept if every estimated gain plus $\sqrt{2V_\ell\log(2K/\delta)/t}$ is at most $\varepsilon$. Otherwise use the fallback of §2. For smaller $L$ use the fallback directly. Conditional false acceptance is at most $\delta/2$. On pilot success the slacks exceed the confidence widths by at least $\sqrt{8 V_\ell\log L/t}$ for each nonzero coefficient, so the fallback probability is $O(L^{-4})$. The sample cap is $O(L)$ at fixed dimensions and tolerance. Expanding $t$ using $r\ge R_A-3\xi$ gives excess over $\Gamma_A L$ at most $O(\xi L+\sqrt{L\log L})$ on pilot success. Adding the pilot proves (7).

## 7. Exact identification of a strict pure saddle by uncoupled learners

We now address the second question, about the square-root loss in the comparison with centralized pure exploration. Exact identification of a strict pure saddle is a different output requirement from §1. Use [Ito, Luo, Tsuchiya and Wu, pp. 4–5](https://raw.githubusercontent.com/mlresearch/v291/main/assets/ito25a/ito25a.pdf#page=5). Each player sees only its own realized payoff. The two signed payoffs are $R$ and $-R$, equivalently one sees $R$ as reward and the other sees $R$ as loss. They draw their actions independently given their histories. Assume a fresh conditional mean equal to the queried entry. The bounded observation version $R\in[-1,1]$ suffices. We give the extension to the conditional subgaussian model in §1, still with a common realized outcome. Two independent private payoff observations would be a different model.

Let $(r,c)$ be a strict pure saddle of value $v$. Its gaps are $v-A_{ic}$ for $i\ne r$ and $A_{rj}-v$ for $j\ne c$. Put
\[
             H=\sum_{\text{these gaps }g}\max\{1,g^{-2}\}.
\]
In the bounded model this is within a factor four of the sum of inverse squared gaps in [Maiti et al., Theorem 1](https://proceedings.mlr.press/v238/maiti24a/maiti24a.pdf#page=3).

**Theorem 3.** For $n,m\ge2$ and $0<\delta\le1/4$ there is a common learning rule taking its own number of arms and $\delta$ as parameters. It uses the round clock, private randomness and its own action and signed payoff history. In self-play it recommends the two correct actions with probability at least $1-\delta$. Both with that probability and in expectation the number of rounds to recommendation is at most
\[
                C H\log(e/\delta)
                \big[\log(eH)+\log\log(e/\delta)\big]^{14}.         \tag{9}
\]
Each player has adversarial external pseudo-regret $o(T)$ even without the self-play assumption. There is no external random seed, observation of opposing actions, prescribed row or column role, or input giving the other player's number of actions. The recommendation is a separate statistic of play. The result does not give a square-root adversarial regret guarantee, a rate for the empirical frequency of the saddle, or an improvement for Tsallis-INF itself.

We prove this by first describing an identification procedure, then placing its samples on a sparse deterministic set of rounds. Conditional means and moment bounds are preserved on these rounds. All sample costs until the last part of §7 refer to the identification rounds only.

### Common observations and orientation

Play uniformly and independently until the first nonzero signed payoff. The player seeing a positive payoff takes the maximizing role and the other takes the minimizing role, negating its own payoffs thereafter when running the identification procedure. Both now have exactly the same scalar observation at each identification round. The matrix for the resulting roles is $A$ or $-A^\top$, with the same gap multiset. Future uniform draws and all later query labels will be generated without observing any opposing action.

Here is a dispersion bound used twice below. If $E$ is a uniform entry then, for any real $u$,
\[
             \mathbb E\min\{1,(A_E-u)^2\}\ge 1/(128H).             \tag{10}
\]
Suppose $n\ge m$ and put $b=\sqrt{(n-1)/(4H)}\le1/2$. At least $3(n-1)/4$ row gaps are at least $b$. If $u\ge v-b/2$ the corresponding entries in column $c$ are at distance at least $b/2$. Their contribution is at least $3(n-1)^2/(64nmH)$. Otherwise the $m$ entries in row $r$ are all at distance at least $b/2$, giving at least $(n-1)/(16nH)$. For $m>n$ negate and transpose. Since $\mathbb E[R^2\mid E]\le1+A_E^2$, Cauchy–Schwarz and (10) at zero give conditional probability at least $1/(256H)$ of a nonzero observation. Thus orientation has a geometric tail.

### Scheduling unknown dimensions

Use epochs with guesses $G=4,8,16,\ldots$. Within each epoch try all ordered pairs of powers of two $N,M$ from 2 to $G$ as nominal dimensions. A player with $a$ actual actions and nominal dimension $b$ follows this rule throughout the query part of a trial.

* If $b/2<a\le b$, label the first $a$ positions by its actions. Assign the other $b-a$ labels cyclically to the first $\lfloor a/2\rfloor$ actions in version one, and to the last $\lfloor a/2\rfloor$ in version two.
* Otherwise map every label to its first action.

Try all four combinations of versions in fixed order. In each trial this defines a fixed nominal game. Its labels need only be translated by their owner. In an incorrect size trial one side is constant, which precludes any strict nominal saddle since both nominal dimensions are at least two. In a correct size trial every real action is represented. The two duplication sets on each side are disjoint and each action has at most three copies. In at least one version combination neither winning action is duplicated, so the nominal game has a strict saddle and nominal complexity at most $3H$. Any certified strict nominal saddle, in any trial, gives the correct actual saddle.

Both learners will compute the same nominal queries, keep the same counters and make the same stops from the common data. Their actual play during a nominal query is a product of point masses. During random-bit generation they instead draw independently from their true uniform distributions. In particular the input from a constant mapping is used only on nominal queries. Separate deterministic caps on query rounds and bit generation rounds end a trial in failure if exceeded.

### Common random indices from private uniform play

We give the details because common observations need not supply independent random bits. In particular all observations at each fixed entry may be noiseless. The construction even permits time-varying conditional noise laws.

Write $I=\lceil\log_2(64G)\rceil$, $a=10^5 I^2$, $b=128Ia$. Use pairs of fresh independent uniform plays. Let $X$ be the first common observation minus the second, $Z=\max\{-a,\min\{a,X\}\}$, and $D$ the corresponding difference of the two true means. Given the history before the pair, $D$ is symmetric. Given both labels, $X-D$ has mean zero and subgaussian variance proxy two. The second labels are drawn from fresh uniform randomness independently of the first outcome. Intervening ordinary learning rounds, if present, do not alter these assertions.

For $G\ge H$ we claim, conditionally on the past before each pair,
\[
             \mathbb E Z^2\ge1/(512H),\qquad
             |\mathbb E Z|\le (32/a^2)\mathbb E Z^2 .              \tag{11}
\]
For $|D|\le a/2$ the clipping bias in conditional mean is at most $\eta=e^{-a^2/32}$ by integrating the tail $2e^{-t^2/4}$ above $a/2$. Here the conditional second moment is at least $D^2/2-\eta^2$. For $|D|>a/2$ the mean differs from the clipped $D$ by at most $\sqrt2$ by contraction, and the second moment is at least $a^2/16$. Thus (10) applied conditionally to one of the two independent entries gives the first inequality. The clipped $D$ has mean zero by symmetry. On the large-difference event the bias bound is at most $16\sqrt2/a^2$ times the conditional second moment. The small-difference error is absorbed since $\eta\le1/(512Ga^2)$ for the stated $a$. This proves (11).

For one bit add the $Z$'s from zero until the sum reaches or crosses $\pm b$, taking its sign. For a partial sum $s$ before exit the conditional expected increment in its square is at least $(1-64b/a^2)\mathbb E Z^2\ge\mathbb E Z^2/2$. The stopped square is at most $(b+a)^2$. Summing first with finite truncation shows that from any current point inside the interval the expected additional pairs are at most $1024H(b+a)^2$. The expected sum of the conditional second moments is at most $2(b+a)^2$. Starting from zero, (11) thus bounds the absolute expectation of the exit position by $64(b+a)^2/a^2$. Allowing overshoot at most $a$, the absolute expectation of the sign is at most
\[
        \frac{64(b+a)^2}{a^2 b}+\frac ab < \frac{1}{10I}.
\]
Consequently an $I$-bit string, even conditional on the history before starting it, has probability at most $e^{1/10}2^{-I}$. Map the integer $J$ it encodes to $\lfloor kJ/2^I\rfloor$ for a list of length $k\le G$ numbered from zero. Each index has conditional probability at most $1.15/k$.

For a cap of $D_0$ bits and failure allowance $\alpha$, budget $O(G(b+a)^2(D_0+\log(1/\alpha)))$ pairs. To check this, in a block of $\lceil2048G(b+a)^2\rceil$ pairs the conditional chance to finish at least one further bit is at least $1/2$ by Markov's inequality. A conditional Bernoulli tail bound over $O(D_0+\log(1/\alpha))$ blocks suffices, for example by applying the exponential moment bound to the indicators of block success. Equivalently extend the process with dummy bits when the search finishes. Analyze the search with uncapped bit generation before charging the timeout event. This avoids conditioning the index distribution on a fast exit.

### The nominal search

We spell out a version of the median elimination idea of [MidSearch](https://proceedings.mlr.press/v238/maiti24a/maiti24a.pdf#page=4). It reuses each random label across a whole side. Let $\alpha=\delta/(10^4 G^6)$ be a per-trial allowance and let $\lambda=\log(10^6 G^6/\alpha)$. Constants in the batch sizes below can be taken universal. Analyze a trial having a strict nominal saddle with gap sum at most $G$, where also $G\ge H$.

Maintain active rows and columns. If the larger side has size $k\ge16$, suppose it consists of rows. For the opposite case negate and transpose for this elimination step. Put $\xi=\sqrt{k/G}/128$. Take an odd number of probes between $100\lambda$ and $100\lambda+2$. A probe draws **one** active row by the bit procedure and estimates each of its active entries by a fresh average of $\lceil 12/\xi^2\rceil$ observations per entry. Each estimate misses by more than $\xi$ with conditional probability below $1/100$.

While the saddle survives, in its column at most $1+64\xi^2 G\le k/8$ rows have payoff above $v-8\xi$, counting the saddle itself. In that column the chance a probe estimate exceeds $v-7\xi$ is at most $1.15/8+1/100$. In any column with fewer than $k/4$ rows at or below $v-6\xi$, the chance of an estimate at or below $v-7\xi$ is at most $1.15/4+1/100$. For each column separately the conditional Hoeffding bound on the probe indicators therefore makes the following conclusions simultaneous except with probability at most $2G e^{-7\lambda}$. The sample median in the saddle column is at most $v-7\xi$, and no column of the second kind has median that low. Here $2(1/2-1.15/4-1/100)^2\cdot100>7$. This argument requires no independence across columns.

Choose a column of minimum median and re-estimate every active row there to error $\xi$ using $\lceil 8\lambda/\xi^2\rceil$ queries per row. Drop the $\lfloor k/4\rfloor$ rows of smallest estimates, breaking ties by label. At least that many estimates are at most $v-5\xi$ while the saddle row's estimate is at least $v-\xi$. It survives. Continue until both sides have fewer than 16 labels. At most $C\log(eG)$ steps are used, since an elimination reduces the product of the two sizes by a fixed factor. Each costs $O(G\lambda)$ queries and $O(I\lambda)$ bits. On the final rectangle estimate every entry to error $1/(10\sqrt G)$ using $\lceil800G\lambda\rceil$ fresh observations each, and take a strict empirical saddle if one exists. The true gaps are at least $1/\sqrt G$, so this finds the true saddle on the good event. If a choice is not available, end the trial in failure.

### Verification and caps

At the proposed pair check every unilateral gap against the remaining **and eliminated** labels. For each difference separately use fresh averages of both entries, each of size $\lceil8\lambda/u^2\rceil$ at radii $u=1,1/2,\ldots,2^{-\lceil\log_2(16\sqrt G)\rceil}$. Certify the gap when the measured difference exceeds $3u$, moving on to the next gap. Reject the trial if a gap is never certified. No nonpositive gap can be certified when the individual errors are all at most $u$. A true gap $g\ge1/\sqrt G$ passes by the first $u\le g/8$, costing at most $C\lambda\max(1,g^{-2})$ observations. Cap the verification at $10^6 G\lambda$ queries, which suffices by the geometric sum. The per-entry tail $2e^{-4\lambda}$ applies even conditional on the decision to take that batch.

On any trial, good guess or bad, there are fewer than $10^5 G^4$ high-accuracy averages to check. This follows already from at most $2G$ eliminations and $2G$ labels for verification. Thus a false certificate has probability at most $\alpha$ conditionally on the past. On a good trial the union bound for those estimates and the medians, plus a bit timeout with probability at most $\alpha$, gives failure probability at most $2\alpha$. The bit cap may use the actual deterministic maximum number of probes for the nominal sizes times $I$ as $D_0$. A trial costs at most $O(G I^8\lambda)$ identification rounds, even on bad guesses. Timeouts, insufficient evidence and failed certificates all cause both players to proceed on the same schedule, since every comparison is on common data.

There are at most $4(\log_2 G)^2$ trials in an epoch. The sum of all false-certificate probabilities is less than $\delta/4$. Once $G\ge3H$, the true nominal sizes are among those tried: the next powers of two are at most twice the actual dimensions and $H\ge K-2\ge\max(n,m)$. At least one trial then satisfies the good conditions. Given the past, the chance of continuing beyond the epoch is at most $2\alpha$. The first such epoch has $G<6H$ for $n,m\ge2$. The sum of costs through it is $O(H\log^{10}(eH)\log(eH/\delta))$. Charging a further $O(H\log(e/\delta))$ rounds for orientation fails with probability below $\delta/4$ for a large enough constant. The geometric tail for orientation and the continuation probabilities also bound the expected cost, including after multiplication by the extra logarithm below. For example at $j$ epochs beyond the first good one the cost grows by at most $C2^j(1+j)^{11}$, while the probability of starting that epoch is at most $2^{-6j}$.

### External regret

Use identification rounds with actual indices $t_\ell=\ell\lceil\log_2(2\ell)\rceil$. Count every intervening round in (9). After recommendation one can continue ordinary learning forever. Until then a player feeds only the ordinary observations to an adversarial bandit algorithm. Equivalently reserve the designated times forever and use arbitrary play there after recommending. This latter implementation keeps the ordinary subsequence deterministic. Each player knows whether a round belongs to it. No coordination is required to obtain the regret guarantee.

For bounded rewards the reserved times contribute at most $O(T/\log(eT))$ to regret against any arm. On ordinary times use exponential weights on importance-weighted losses in $[0,1]$, restarted on doubling horizons. For clarity, for $a$ actions and a block of length at most $D$, use probabilities proportional to the current weights, $\widehat\ell_i=\ell_i{\bf1}_{i\text{ drawn}}/p_i$ and multiply weights by $\exp(-\gamma\widehat\ell_i)$. The log-weight inequality $e^{-u}\le1-u+u^2/2$ for $u\ge0$ gives expected regret at most $\log(a)/\gamma+\gamma aD/2$ against each arm since the conditional expectation of $\sum p_i\widehat\ell_i^2$ is at most $a$. Taking the optimizing rate and summing gives $O(\sqrt{aT\log(ea)})$ for bounded rewards. This is external pseudo-regret against nonanticipating opponents, with the maximum over comparators outside the expectation as in [Ito et al., (2)](https://raw.githubusercontent.com/mlresearch/v291/main/assets/ito25a/ito25a.pdf#page=5).

For arbitrary fixed finite means and conditional subgaussian noise one may clip signed payoffs to $[-\log(eD),\log(eD)]$ in each ordinary block and rescale. The extra factor $\log(eT)$ on the square-root term is harmless. For fixed bound $B$ on the magnitudes of the means, the clipping bias per arm per round is at most the integral of $2e^{-t^2/2}$ above $\log(eD)-B$ for large $D$. Summed over the doubling blocks its contribution is finite. The reserved times now cost at most $2B$ each in expectation. The result remains $o(T)$. On the identification rounds one uses the original observations. The extra logarithm in calendar time and the preceding tail estimates prove (9).

### Comparison and an information boundary

For bounded means the order $HL$ up to logarithms matches the centralized strict identification benchmark. Consider procedures required to avoid false strict certificates on **all** matrices, even if they can run forever when there is no strict saddle. In the unrestricted Gaussian model the following comparison applies. Alter a single unilateral entry by twice its gap in the improving direction. Reporting the original pair now has probability at most $\delta$, compared with at least $1-\delta$ before. Binary change of measure forces expected count $\Omega(L/g^2)$ on this entry. Coupling up to its first query also forces probability at least $1-2\delta$ of querying it. These arguments give $\Omega(\sum_g[1+L/g^2])$, hence $\Omega(HL)$ for bounded means. For unrestricted means the constant-per-entry part need not be multiplied by $L$, so the match there allows a confidence logarithm. For bounded observations a matching hard class takes means in $[-1/4,1/4]$ and signs in $\{-1,1\}$ with those means. The alternatives stay within $[-3/4,3/4]$, and each shifted-entry relative entropy is $O(g^2)$ by the Bernoulli chi-squared bound. The upper procedure has the stated certificate soundness, since every acceptance requires successful verification. We do not use a lower bound assuming every altered matrix still has a strict saddle.

The requirement of two actions on each side is relevant when agents do not know the other dimension. Suppose singleton opponents must also be handled without any information about their size. Against a one-row game $(0,1/4)$, the minimizing two-action learner must recommend the first column after some finite time $t$ with probability at least $1-\delta-o(1)$ as $t$ grows. Make arbitrarily many copies of the row and replace one uniformly hidden row by $(3/4,1/2)$. Now the unique strict saddle uses the second column. Until the hidden row is played the column history has the same law as before, using deterministic payoffs. The probability of playing that row by $t$ is at most $t/n$ by comparison to the all-copies experiment with the same large row count. Thus no such finite-time recommendation guarantee is possible for both classes. When a singleton side is announced, direct best-arm identification suffices. This distinction concerns what is known locally.

## 8. Relation to earlier work and limits

[The 2025 question](https://raw.githubusercontent.com/mlresearch/v291/main/assets/maiti25b/maiti25b.pdf#page=2) asks about arbitrary real matrices, two separate regret inequalities and a confidence-independent pair of functionals. One must specify which comparisons are pointwise and which use a single learner. Section 4 disproves that functional form in its uniform two-sided reading, even on strict pure games with polynomially bounded entries in the dimension. The replacement (1) loses at most a dimension logarithm, removed for $L\ge16\log(eK)$. Section 5 shows why pointwise optimality at fixed dimensions as $\delta$ goes to zero can coexist with failure of simultaneous adaptation at fixed confidence.

Several earlier results are close to parts of this analysis.

* [Maiti, Jamieson and Ratliff, Theorems 7 and 8](https://proceedings.mlr.press/v206/maiti23a/maiti23a.pdf#page=8) study two-column games with a unique equilibrium. [Jiang and Zhang](https://arxiv.org/pdf/2602.12513#page=1) use linear programs and give a bias guarantee involving conditioning parameters. Here success is tested on the realized proposed pair, including at degeneracies.
* [Degenne and Koolen](https://arxiv.org/abs/1902.03475) develop the multiple-answer characteristic time. [Poiani, Bernasconi and Celli](https://arxiv.org/abs/2505.22473) treat infinite answers, including matrix games. Their [Appendix A.4, Eq. (5)](https://arxiv.org/pdf/2505.22473#page=15) with its [remark on p. 17](https://arxiv.org/pdf/2505.22473#page=17) explicitly uses a bound on **the sum** of the regrets for the matrix-game application, giving a convex answer set. In (6) we apply the characteristic-time idea to each separate deviation and evaluate the distance to the invalidating half-space. The covering argument in §6 does not assume convexity of the set of answers.
* [Hu and Simchi-Levi](https://doi.org/10.2139/ssrn.7775979) already report a finite-sample lower bound, adaptive answer and allocation selection with fresh validation, and pointwise asymptotic optimality with a cube-root relative remainder for games in $[-1,1]$ with both sizes at least two. This comparison is based on their public abstract. Section 6 should be read in light of that precedent. On the unrestricted model all real alternatives are legal, the leading constant can approach zero as the matrix changes, and (7) has a uniform **additive** error. The unseen-entry test, the switches in (3) and the deletion construction all use the unrestricted model. They give no obstruction of the same size for a known fixed payoff box.
* The strict saddle question in [Maiti, p. 4](https://raw.githubusercontent.com/mlresearch/v291/main/assets/maiti25b/maiti25b.pdf#page=4) and [Ito et al., p. 14](https://raw.githubusercontent.com/mlresearch/v291/main/assets/ito25a/ito25a.pdf#page=14) concerns identification from self-play. Section 7 uses a version of the centralized median search of [Maiti, Boczar, Jamieson and Ratliff](https://proceedings.mlr.press/v238/maiti24a/maiti24a.pdf#page=3). The issue is implementing the queries and the randomness with private action labels and a single observed reward or loss. It uses a common clock and a common procedure in self-play. [Fiegel et al., §§5–6](https://arxiv.org/pdf/2604.16087#page=5) study the harder target of convergence of the played iterate. Their simulation of joint exploration uses a common random seed. A guarantee for independently designed learners with no agreement on a procedure, or for two separate noisy draws at the played entry, is outside the result.

The precise dimension loss in (2) at low confidence, the logarithms in (4) and (9), and the tradeoff with a prescribed adversarial regret rate remain open here. No priority claim is made.

## 9. When observations happen to be noiseless

There is a third pointwise experiment. Require the **same** PAC guarantee on every matrix with every admissible conditional noise law. Measure the expected cost at $A$ when every sample of an entry equals that entry, an event the learner is not promised. Call this infimum $T_0(A)$. In this experiment the cost of ruling out a displacement is governed by the largest possible atom at the nominal observation.

### The exact cost of matching a deterministic observation

Set $\phi(0)=0$. For $d>0$ define
\[
      d^2=\frac{2t}{1-e^{-2t}},\qquad
      \phi(d)=\log(1+e^t),                                         \tag{12}
\]
with the continuous value $d=1$ at $t=0$. The right side of the equation for $d^2$ increases strictly from zero to infinity. Its reciprocal is $\int_0^1 e^{-2ut}\,du$. For any centered 1-subgaussian random variable, the maximum possible probability of an atom at $d$ or, separately, at $-d$ is $e^{-\phi(d)}$. More generally this bounds the probability of any event on which the conditional mean has absolute value at least $d$.

Indeed, collapse the event and its complement to their conditional means. Jensen preserves the moment generating function bound. If the event has probability $p\in(0,1)$, the collapsed variable is, up to sign, a centered Bernoulli with parameter $p$, multiplied by at least $d/(1-p)$. Put $t=\log((1-p)/p)$. The sharp subgaussian variance proxy of the centered Bernoulli is
\[
                   (1-2p)/(2t).
\]
This is the [Kearns–Saul inequality with sharpness](https://arxiv.org/pdf/1405.4496#page=1). One proof writes the log moment at $\lambda$ as
\[
   \log\cosh((\lambda-t)/2)-\log\cosh(t/2)+(\lambda/2)\tanh(t/2).
\]
Use the upper tangent of $u\mapsto\log\cosh(\sqrt u)$ at $u=t^2/4$. Its derivative is decreasing since $\tanh r-r/\cosh^2 r$ is nonnegative for $r\ge0$, as seen by differentiation. Equality holds at $\lambda=2t$, using the variance limit for $t=0$. Thus $d^2\le 2t/(1-e^{-2t})$, with equality achieved by the indicated two-point law. Null and certain events are immediate. This proves (12), including the event version.

We will use the following global bounds, with absolute constants:
\[
 d^2/2\le\phi(d),\quad
 \phi(d)\asymp f(d):=d^2+\frac{d}{\sqrt{\log(e+1/d)}},\qquad
 0<\phi'(d)\le C(1+d)\quad(d>0).                                  \tag{13}
\]
The first follows from the subgaussian tail. As $t\to-\infty$, $d\sim\sqrt{-2t}\,e^t$, $\phi(d)\sim e^t$ and $d'(t)\sim d$. As $t\to\infty$, $d\sim\sqrt{2t}$, $\phi(d)\sim t$ and $d'(t)\sim1/d$. These follow by differentiating the defining expression for $d^2$. On compact intervals the derivative of $d$ is positive, including at zero by the integral formula. This proves the other two bounds. In particular $\phi(ad)\asymp_a\phi(d)$ for each fixed $a>0$. Since $f(d)/d$ is increasing, a weighted average of nonnegative $d_i$ of at least $g>0$ under probabilities $\pi_i$ gives
\[
             \sum_i \pi_i\phi(d_i)\ge c\phi(g).                     \tag{14}
\]
The terms with $d_i\ge g/2$ carry at least $g/2$ of the average.

### Two characterizations

For positive slacks put
\[
       g_\ell=s_\ell/(a_\ell/2),\quad D_0(z)=\sum_{\ell:a_\ell>0}1/\phi(g_\ell),
       \qquad F_0(L)=\inf_z\{S(z)+L D_0(z)\},
\]
using $g_\ell$ only for nonzero gains. Define $\Gamma_0$ to be the infimum of $\sum_e w_e$ over answers $z$ and **positive real budgets** $w$ satisfying
\[
    \sum_e w_e\phi(|h_e|)\ge 1
      \quad\text{for every }h\text{ for which }z\text{ is invalid at }A+h.          \tag{15}
\]
These weights are unnormalized. We suppress the dependence on $A$ and $\varepsilon$ and continue to exclude the trivial game.

**Theorem 4.** In the confidence range of Theorem 1,
\[
     c F_0(L)/\log(eK)\le T_0(A)\le C F_0(L),
\]
and the denominator can again be removed when $L\ge16\log(eK)$. Furthermore
\[
 \inf_z D_0(z)\le 2\Gamma_0\le C\inf_z D_0(z),\qquad
 \Gamma_0 L-O(\log L)\le T_0(A)\le\Gamma_0 L+O(1)                    \tag{16}
\]
in the second comparison for fixed dimensions and accuracy as $L$ grows, uniformly over $A$. A single procedure attains the last upper bound. For example the inverse squared small gap in $D$ becomes an inverse gap times a square root of a logarithm in $D_0$. A known deterministic observation model would permit reading every entry once.

To see the design comparison, (15) forces positive slacks, since arbitrarily small moves can invalidate a boundary answer. For each row with a nonzero gain, raise that row by just over $g_i$. Taking a limit gives $\sum_j w_{ij}\ge1/\phi(g_i)$. Likewise for columns. Conversely allocate $C|c_{\ell e}|/(a_\ell\phi(g_\ell))$ for each nonzero gain and sum, adding arbitrarily small positive padding. Invalidating that gain requires average absolute displacement at least $g_\ell/2$ with probabilities $|c_{\ell e}|/a_\ell$. Apply (14). This proves the comparison and shows that $\Gamma_0$ is finite, positive and uniformly bounded above using an exact equilibrium and $g_\ell\ge\varepsilon$ there. For positivity at each fixed $A$ take a coordinate of mass at most $1/2$ on a nonsingleton side, as in §6.

### Validation by a match

Use a reference matrix $B$ and the budgets in (15) computed at $B$. Draw $\lceil(L+\log 2)w_e\rceil$ fresh observations per entry and accept exactly when every observation matches $B$ at its entry. If the answer is invalid at the actual matrix, the conditional chance of such a match is at most $\delta/2$ by (12), (15) and multiplication of conditional probabilities. Use the fresh fallback of §2 otherwise, meaning whenever the validation test rejects.

For the pointwise bound take the infimum over procedures with fixed references, comparing at $B=A$. In the explicit design from (14) keep zero budgets on unused entries, since its proof works without padding. This costs $O(S+L D_0)$ and always accepts at deterministic $A$. References can be restricted to rational matrices with rational tolerances if desired. For instance choose a box containing $A$ with center $B$ and radius $r$, accept when each observation lies within $r$ of the reference entry, and take $2r$ less than one fourth of the minimum $g_\ell$ at $B$. If the answer is invalid then for some gain the weighted average of $(|h_e|-r)_+$ is at least $g_\ell/2-r$ for $h$ measured from $B$. The event version of (12) and (14) give the same conclusion after increasing the absolute design constant. Positive-slack proposals and costs can be approximated within the same strategy support.

For the sharp upper bound take one pilot observation per entry to obtain $B$. Choose a feasible answer and positive weights within $1/L$ of the infimum in (15) at $B$, then use exact-match validation on fresh data. Conditional error control holds for every pilot. At deterministic $A$ the reference equals $A$, so the total cost is at most
\[
                2P+(L+\log 2)(\Gamma_0+1/L).
\]
Measurable selection suffices here. To see it, scale any feasible positive design up by $1+\eta$ for $\eta>0$. All replies within cost one for the enlarged design now have strictly positive slacks. Otherwise a small move through an equality would contradict (15) for the original design. Zero gains already have positive slack. This strict feasibility condition on the closed cost ball is open in the reference, answer and positive weights, by continuity and local uniform compactness of these balls from (13). Thus countably many rational candidates suffice, their strict eligibility sets are open in $B$, and one can take the first eligible candidate within $1/L$ of the measurable infimum. No efficiency of this selection is asserted.

### Lower bounds on deterministic transcripts

A fixed displacement $h$ has a legal alternative at $A+h$ that returns each nominal observation with probability $e^{-\phi(|h_e|)}$ independently at entry $e$. On a path with counts $N$, put $C_h(N)=\sum_e N_e\phi(|h_e|)$. The chance of reproducing its observations given the learner's random tape is precisely $e^{-C_h(N)}$. Thus under the nominal experiment
\[
 \Pr(\text{output invalid at }A+h,\ C_h(N)\le b)\le\delta e^b.        \tag{17}
\]
No conditioning on the output under the alternative is needed.

For the sharp converse consider a valid response stopped at time $\tau$ with
\[
      \tau+P < \Gamma_0(L-C\log L).
\]
Then $w_e=(N_e+1)/(L-C\log L)$ cannot satisfy (15), so there is an invalidating displacement with $\sum_e(N_e+1)\phi(|h_e|)<L-C\log L$. Each $|h_e|\le\sqrt{2L}$ by (13). Round each coordinate on a fixed lattice of mesh $L^{-3}$ in the direction increasing the violated linear gain. This remains invalidating and by (13) increases cost by at most $O((\tau+P)(1+\sqrt L)L^{-3})=o(1)$. Uniformity uses the uniform upper bound on $\Gamma_0$. There are $O_P(L^{4P})$ lattice points needed. Apply (17) and take $C=4P+5$, adding the nominal error. This gives early stopping probability $O(L^{-3})$ and proves (16).

For the dimension-uniform bound, first repeat the proof for $L\ge16\log(eK)$ in §3. The same spike test controls $S$. Use $d_\ell=1/\phi(g_\ell)$, infinity on a boundary, zero on a zero gain. If $D_0>2^{14}T/L$ on a short transcript some $d_\ell>256 b_\ell/L$, with $b_\ell$ as in §3. For its rounded $U$ the fixed row or column displacement of magnitude $\phi^{-1}(L/(2U))$ exceeds $g_\ell$. On the count event $M_\ell\le U$ apply (17) with $b=L/2$. This improves the fixed-alternative tail to $e^{-L/2}$, proving the claim.

For all $0<\delta\le1/4$, repeat the joint test of §3 with $B_0=C_1 T\log(eK)/L$ and
\[
 Z_\ell=16W_\ell\phi^{-1}\left(\frac{1}{B_0\max\{U_\ell,1/K\}}\right).
\]
The same qualifying rule $U_\ell\le\min\{1,d_\ell/B_0\}$ on $d_\ell\ge B_0/K$ gives half-width at least $16g_\ell$. Thus the same invalidity probability applies. Use the matching alternative from (17) for the unspiked displacement, keeping the same observations on unmarked entries in the spiked experiment. Coupling up to a first marked query still works. In place of the Gaussian relative entropy, the relative entropy from the deterministic transcript to the matching alternative for fixed $h$ is $\mathbb E C_h(N)$, by the matching probability on each stopped path with the learner's randomness included. By (13), $\phi(|z-z'|)\le C_2(\phi(|z|)+\phi(|z'|))$. Consequently the expected relative entropy in the augmented experiment is at most $C_3 T\log(eK)/B_0$, using the same truncated reciprocal integral as in §3. Choose $C_1\ge4096 C_3$ to obtain the same contradiction when $F_0(L)>1024T+8B_0L$. This completes the proof.

### A direct finite test for the switch

The order in (3) also holds with $F_0$ for that family. The lower arguments use only individual ratios $g_\ell\le3$, and (13) bounds the costs in both upper constructions. A useful check on the middle confidence level is the following direct path argument, with no optimization or infinite alternatives.

Take $k\ge8$, $\delta=e^{-k}$ and deterministic nominal observations. Call a row light if $x_i\le1/8$. On a valid output, consider a nonzero column $j$.

* If $y_j>1/(16k^2)$ then every light nonzero row $i$ must have sampled $(i,j)$ at least once, outside a bad event of probability at most $k^3\delta$. Indeed raising that entry by $64 k^4$ increases its row gain by more than $(7/2)k^2$, exceeding its slack of at most $3/2+k^2$. Use (17) at count zero and take a union bound.
* If $y_j\le1/(16k^2)$ then each light row in group $j$ has slack at most $25/16$. Raise that entire row by $15/8$, increasing the gain by at least $105/64$. The changed observations on this row can equal the old entries with probability $1/16$, otherwise giving the old entries plus two. These laws are admissible by Hoeffding's lemma. On paths with row count at most $k/8$ the matching probability is at least $16^{-k/8}$. The probability of any such exception is at most $k^2\delta\,16^{k/8}$.

Write nonzero rows as $(g,l)$. Outside these exceptional events and nominal failure, for every $g,l,j$,
\[
  1\le 8x_{(g,l)}+8x_{(j,l)}+N_{(g,l),j}+(8/k)M_{(j,l)}.
\]
Sum over the three indices. The two mass terms cost at most $16k$ and the two count terms at most $9\tau$, giving $\tau\ge k^3/12$. In particular a learner given no assurance of determinism must sometimes pay cubic cost on a deterministic strict game. This is a property of noise-robust correctness.
