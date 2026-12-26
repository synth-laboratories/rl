# Memory, metric choice and the path selected by early stopping

Suppose every task seen so far can be classified by a single linear predictor. The next task may still force a learner to recover information about almost **every** old example. This can happen in three dimensions, even if the new task is just one point. Two dimensions are different. We give the memory threshold, a sharp bound on the condition number needed for a quadratic update, and a geometric algorithm for computing what early stopping selects instead.

These are answers to the two questions in [FRL-811](../../../questions/FRL-811/v1/) and [Evron et al., §§5.2 and 7](https://arxiv.org/pdf/2306.03534v1#page=8). The memory model, access to the current task and stopping rule matter.

| Setting | Result |
| --- | --- |
| Metric chosen before seeing the new task | Even unlimited history fails in dimension two for small joint margins. |
| Current task visible, unlimited history | A quadratic metric always suffices. With unit-bounded inputs and joint margin $\gamma$, the exact worst-case condition number in dimension at least two is $\max(1,\gamma^{-2}-1)$. |
| No margin promise, current task visible | A constant amount of geometric information suffices in dimensions one and two. For $D\ge3$ no bound depending only on $D$ suffices in the finite-word or piecewise analytic real models below. |
| Fixed $D\ge3$, positive margin $\gamma$, $b$ fractional bits | The optimal retained state in bits, including the predictor, is $\Theta_D(b+\gamma^{-(D-2)/2})$ for sufficiently fine inputs. We give a streaming construction, with no restriction on computation time. |
| Early-stopped gradient flow | Follow a finite polygonal path and stop on the unit-margin boundary. The two losses can give different paths. We characterize agreement with Euclidean projection and give sharp error rates both for fixed data and uniformly over streams. |

In the last row, the uniform bound does **not** grow with the number of tasks. The distinction from the fixed-data rate is real even on a first task with two samples.

## 1. What a metric can implement

Absorb the label into its feature vector $a=yx$. Each task is a nonempty finite list of such rows. Define
$$
W_t=\{w:a^\top w\ge1\ \text{for each row of task }t\}.
$$
Assume strict joint separability. Zero forgetting means membership in **all** past and present $W_t$ after every task. We start at zero. In the first part the output must be the exact projection of the previous $w$ onto the current $W_t$ in some positive definite metric $B$. Unless stated otherwise the learner sees the current task first. The past can be used only through its state. This is Scheme 4 itself. Directional descent on a finite regularized loss and guarantees at a particular regularization strength are separate questions.

If $w$ is already feasible on the current task the projection is $w$ for every metric. Otherwise a proposed point $w+d$ is implementable precisely when it is feasible and **some tight current row $a$ was violated at $w$**. Indeed the projection condition is
$$
Bd=\sum_{\text{tight current }a}\lambda_a a,\qquad \lambda_a\ge0.
\tag{1}
$$
Taking the inner product with $d$ gives necessity. Conversely $a^\top d>0$ and one can send $d$ to $a$ by
$$
B=\frac{aa^\top}{a^\top d}+I-\frac{dd^\top}{d^\top d}.
\tag{2}
$$
The two nonnegative quadratic forms have no common nonzero null vector. This also gives a rational implementation on rational data.

In particular, from a predictor feasible on the past, move towards a strict joint solution just until every new inequality holds. A last constraint to become satisfied gives (1), and convexity keeps every past inequality true. The difficulty lies in finding the direction using little memory.

## 2. Optimal conditioning and the order of information

Assume $\|a\|\le1$ and some unit $u$ has $a^\top u\ge\gamma>0$ for all rows, with $0<\gamma\le1$. The same promise can be made on each finite prefix. The algorithm need not know the separator.

**Theorem 1.** For $D\ge2$, among online rules with access to the whole history and the current task, the smallest uniform bound on $\kappa(B)$ that guarantees zero forgetting is
$$
\max\{1,(1-\gamma^2)/\gamma^2\}.
\tag{3}
$$
In dimension one the answer is one. If the metric must be chosen before seeing the current task, zero forgetting in $D\ge2$ is possible for $\gamma\ge 1/\sqrt2$ and impossible for $\gamma<1/\sqrt2$.

We use the classical turning-angle formula for positive definite matrices, [Knyazev and Lashuk, Theorem 2.1 and Lemmas 2.2–2.3](https://arxiv.org/pdf/math/0605767#page=4). For $d^\top v>0$ the least condition number of a positive definite map sending $d$ to $v$ is $(1+\sin\theta)/(1-\sin\theta)$ with $\theta$ their angle. To see the lower bound, rescale the map by twice the reciprocal of the sum of its extreme eigenvalues. The distance from the identity in operator norm is then $(\kappa-1)/(\kappa+1)$. The distance from a unit vector along $d$ to the line of $v$ is $\sin\theta$. Conversely let $e$ be the unit vector along $d$, and $z$ its projection on the line of $v$. For nonzero angle, a symmetric orthogonal reflection $Q$ sends $e$ to $(z-e)/\sin\theta$. Then $I+\sin\theta\, Q$ sends $e$ to $z$, and positive scaling finishes. Zero angle uses a scalar map.

For the upper bound choose the minimum Euclidean norm increment satisfying
$$
a^\top d\ge0\quad(\text{past}),\qquad
a^\top d\ge1-a^\top w\quad(\text{current}).
$$
Large multiples of the separator are strictly feasible. Skip a zero increment. By the optimality conditions $d=v+h$ with $v$ a nonnegative combination of tight current normals, $h$ a nonnegative combination of old normals perpendicular to $d$. Thus $d^\top v=\|d\|^2$ and (1) holds for a metric sending $d$ to $v$. When $h\ne0$, both $h$ and $v$ make angle at most $\arccos\gamma$ with $u$, by the norm and margin bounds. Consequently
$$
2\gamma^2-1\le\frac{v^\top h}{\|v\|\|h\|}=-\frac{\|h\|}{\|v\|}.
$$
The sine of the turning angle is $\|h\|/\|v\|$. This proves the upper bound, including the case $h=0$. For $\gamma\ge1/\sqrt2$ the identity metric works without knowing the new normals in advance. In one dimension all rows have the same sign and the same conclusion holds at any margin.

For the lower bound take $\gamma<1/\sqrt2$, $c=1-2\gamma^2$, $s=\sqrt{1-c^2}$. The first task consists of $e_1$, forcing $w_1=1$ in the first coordinate. Choose the next single row
$$
a=-c e_1\pm s e_2
$$
with the sign making $a^\top w\le-c$. The normalized sum of the two rows certifies margin $\gamma$. Zero forgetting requires $d_1\ge0$. Thus $a^\top d\le s\|d\|$ and the angle between $d$ and $Bd$, a positive multiple of $a$, has sine at least $c$. This gives (3). The construction is online-adversarial. For a deterministic rule it selects one of two fixed sequences.

Finally, suppose every metric including the first is chosen before its task. Choose the coordinate axis $e_1$ along an eigenvector of the first metric. The first output is then exactly $e_1$. Both second rows are violated. Once the second metric is known, at least one sign has $e_1^\top B^{-1}a<0$ because their average is $-c e_1$. Its update violates the first task. This argument permits observation of the chosen metric and does not give an oblivious randomized failure probability.

## 3. What must be remembered?

Memory counts all state retained between tasks, including the predictor. There is no archive available to the learner. A task can be inspected as a read-only batch during its update. We permit arbitrary computation time and describe the precision explicitly.

* **Finite storage.** Coordinates are multiples of $2^{-b}$ in $[-1,1]$. For the sharp margin theorem take $0<\gamma\le1/2$ and $b\ge\log_2(1/\gamma)+C_D$. A known dyadic lower bound within a factor of two of $\gamma$ suffices for the algorithm.
* **Exact real storage.** Inputs may be real. Fixing the random tape, the retained real coordinates as functions of a finite real input family must be analytic locally outside a null set, with discrete control state locally fixed there. It is enough to have countably many open pieces covering almost every input, with these properties on each piece. We impose the condition on the polynomial family used below, with respect to its free parameters. Terminating real arithmetic and comparison programs with analytic operations on their domains satisfy it. Indeed there are countably many finite branches. On each local analytic domain a comparison to zero is locally fixed except on a null set unless its analytic difference vanishes identically, in which case it is fixed too. The same reasoning handles roots with a separate branch at zero. We allow unrestricted measurable decoding from the state. Randomized algorithms have measurable operations and randomness independent of the inputs.

**Theorem 2.** For fixed $D\ge3$, the optimal worst-case retained bit count with the above margin and precision is
$$
\Theta_D\!\left(b+\gamma^{-(D-2)/2}\right).
\tag{4}
$$
For $D=1,2$ it is $\Theta_D(b)$ under the same conditions. No bound on the number of tasks is needed. The lower bound permits success probability $2/3$ on each fixed valid stream. The upper bound is deterministic and uses exact quadratic projections.

Without a known positive common margin, for each $n$ there are two-task instances in dimension three with $O(n)$ past examples requiring $\Omega(n)$ bits even at $O(\log(n+1))$ bits per input coordinate. On unrestricted real inputs, the same size of history requires $\Omega(n)$ **real coordinates** in the exact model, even with countable extra discrete state and constant success probability. Both lower bounds on history apply already to returning a consistent predictor, independently of how it is updated. The $b$ term in (4) uses the exact metric projection requirement.

A bound counting unrestricted infinite-precision reals with arbitrary encoders would not express a memory limit. An arbitrary finite list of vectors can be encoded injectively in one real by interleaving uniquely chosen digit strings and encoding the length. Even the convex hull of all signed rows, a sufficient summary, could be encoded in this way. The real lower bound rules out this loophole for ordinary piecewise analytic algorithms. The bit theorem permits arbitrary encoding.

The dimensions and the accuracy requirement distinguish this result from other memory bounds. [Dagan, Kur and Shamir, Theorem 5](https://arxiv.org/pdf/1902.03498#page=7) prove a quadratic lower bound in a growing dimension for streaming separation. [Chen, Papadimitriou and Peng](https://arxiv.org/pdf/2204.10830#page=1) study continual learning with PAC guarantees. [Andoni et al.](https://arxiv.org/pdf/2007.03633#page=1) treat approximate optimization and point estimation for a regularized SVM. Here the task boundary is the only place a memory limit is imposed. Two tasks and fixed dimension suffice.

### Dimensions one and two

In dimension one all rows have one sign. In dimension two the positive hull of the rows is a pointed wedge of angle strictly less than $\pi$, possibly a single ray. Two extreme rays suffice to update the wedge. Store directions only. Given the new task, find a vector $d$ strictly positive on both extreme directions of the updated wedge, for instance the sum of unit extreme directions. Increase $w$ along $d$ by
$$
\max\left(0,\max_{a\ {\rm current}}\frac{1-a^\top w}{a^\top d}\right).
\tag{5}
$$
Every previous margin is nondecreasing. Equation (2) implements each nonzero move. This uses constant real storage, no lower bound on the angles, and no old datasets. The bit bound, where accumulation of denominators must be controlled, follows from the algorithm in §6.

## 4. A single new row reads any chosen part of the history

Write $p=D-2\ge1$ and the coordinates of a predictor as $(X,Y,Z)$ with $X\in\mathbb R^p$. Put $n$ centers $q_i$ in $[0,1]^p$ on a grid of spacing $8h$, where $0<h\le1/8$ is dyadic. We can fit $\Theta_D(h^{-p})$ centers. Write
$$
Q_i=Y-2q_i^\top X+\|q_i\|^2 Z .
$$
The first task contains the following two rows per center, using parameters $\theta_i\in(-1,1)$,
$$
Q_i-h^2 Z\ \ge\ h\left|X_1-(q_{i1}+h\theta_i)Z\right|.
\tag{6}
$$
The second task, independent of the parameters, selects $j$ by its one row
$$
(1+2\epsilon)h^2 Z-Q_j\ \ge\ 0,\qquad 0<\epsilon\le1/8.
\tag{7}
$$
These displays give normal vectors by moving everything to the left and expanding the absolute value into two signs. Each signed linear form is multiplied by the same small dyadic $\sigma_D>0$ and required to be **at least one**, as throughout. Thus (6)–(7) hold strictly. They force $Z>0$ and
$$
\left|\frac{X_1/Z-q_{j1}}h-\theta_j\right|<2\epsilon .
\tag{8}
$$

Every query is valid. Before normalizing, a strict separator is
$$
Z=1,\quad X=q_j+h\theta_j e_1,\quad
Y=\|q_j\|^2+2h\theta_j q_{j1}+(1+\epsilon)h^2.
$$
At $j$ all three slacks before row scaling are $\epsilon h^2$. For another $i$, writing $r=\|q_j-q_i\|\ge8h$, each slack is at least $r^2-3hr-2h^2+\epsilon h^2$. For example take $\sigma_D$ the largest dyadic power of two at most $1/(8(D+1))$. Both the raw row norms and the displayed separator norm are below $1/\sigma_D$. The resulting unit-margin-direction guarantee is at least $\sigma_D^2\epsilon h^2$. One may scale the predictor further to satisfy the unit right-hand sides.

### Bit lower bound

Set $\epsilon=1/8$, choose independent fair signs $\theta_i=\pm1/2$, and consider query $j$. The sign of (8)'s estimate reads the $j$th bit. For all sufficiently small $\gamma$ take the smallest dyadic power $h$ with $\sigma_D^2 h^2/8\ge\gamma$. All coefficients are dyadic with at most $\log_2(1/\gamma)+O_D(1)$ fractional bits. Thus $n=\Theta_D(\gamma^{-p/2})$ bits are encoded in the first task. The state is a one-way message. For completeness, condition on all the algorithm's random coins. Each bit has conditional entropy given message and coins at most $H_2(1/3)$ **on average**, since it is recovered with error at most $1/3$ and its error indicator determines it given the estimate. Subadditivity gives at least $n(1-H_2(1/3))$ bits of information in the message, with $H_2$ binary entropy in bits. Taking $p=1$ and $h$ of order $1/n$ gives the stated unbounded-history obstruction.

An equivalent finite-sum proof helps check the randomized constant. For a fixed seed let the decoder predict a word $c(m)$ from each message $m$ by answering all $n$ queries. Assign a word $b$ the product probability $Q_m(b)$ with independent coordinates matching $c(m)$ with probability $2/3$. For a fixed input $b$ the expected log probability under its own message is at least $n\ell$ where $\ell=(2/3)\log(2/3)+(1/3)\log(1/3)$. Jensen's inequality gives expected probability at least $e^{n\ell}$. But for each seed the sum over $b$ of $Q_{m(b)}(b)$ is at most the number of messages by summing over all messages. Thus at least $(2e^\ell)^n$ messages are needed. Only finitely many encoder and predicted-word tables are possible when memory is finite, so one may aggregate seeds inducing the same tables.

For the $b$ term, even the first row $t e_1$ with $t\in[1/2,1]$ dyadic forces first coordinate $1/t$ in the retained predictor by (1). There are at least $2^{b-1}$ choices, so $\Omega(b)$ bits are needed. For bounded error, with fixed coins a state can be correct for only one choice, and averaging over uniform $t$ gives the same order. This term covers the remaining range of $\gamma$ bounded away from zero for fixed $D$.

### Real-coordinate lower bound

Now let the parameters be uniform on $(-1,1)^n$ with independent coordinates and allow arbitrarily small $\epsilon$. Suppose the state contains at most $k$ reals. With the random tape fixed, on each analytic piece write $f$ for the map from $\theta$ to these reals, padding shorter states. Discrete data are fixed on the piece. At each parameter point the row span of $Df$ contains at most $k$ distinct coordinate vectors.

Here are details of why, for a uniform query index, the limiting success probability as $\epsilon\downarrow0$ is at most $k/n$. On connected open subpieces the ranks of $Df$ and of each $D(f,\theta_j)$ are locally constant off a null set. Use a maximal nonvanishing minor for each rank and the null-zero-set property of a nontrivial real analytic function. A rank identically zero needs no minor. For $e_j$ outside the row span, the augmented rank is one greater. Choose local coordinates consisting of independent output components of $f$, the coordinate $\theta_j$ and further coordinates completing a chart. The inverse function theorem supplies such charts. On small rectangular boxes the other outputs of $f$ depend only on the selected output components since the rank is constant. For fixed values of those components a decoder, however discontinuous, has a single estimate in (8). The admissible $\theta_j$ interval has length at most $4\epsilon$. The input density in the chart is locally bounded, so the success mass there tends to zero. Use a countable cover by relatively compact boxes and a finite approximation in measure. Thus only points with $e_j$ in the row span contribute in the limit superior. Sum over $j$ and average over the random tape using boundedness. If termination is almost sure on each valid input, Fubini gives termination on almost every input for almost every tape, using a countable sequence of query accuracies tending to zero. The map on nonterminating inputs can be assigned an arbitrary failure symbol.

A worst-case guarantee of probability $2/3$ therefore requires $k\ge 2n/3$. For a deterministic exact rule there is a shorter proof. Two distinct parameters have disjoint admissible intervals for a sufficiently fine common query. The state map is injective, so on any open analytic piece it needs at least $n$ coordinates by invariance of dimension. Neither argument treats a floating-point word as an unbounded-precision real.

## 5. A compressed table of empty balls

We prove the upper bound in (4). An approximate convex hull in an affine chart is a natural starting point. The familiar worst-case number of points in dimension $r$ is of order $\gamma^{-(r-1)/2}$, as reviewed by [Blum et al.](https://arxiv.org/pdf/1712.04564#page=1). Storing the coordinates of that many points would still cost a precision factor in bits. We instead store rounded squared distances with a lossless code for the table.

Take $D\ge2$ and let $g$ be a dyadic power in $(\gamma/2,\gamma]$. Split each row $a$ by the index of its largest absolute coordinate (first in ties) and that coordinate's sign. Divide by $\alpha=\|a\|_\infty>0$. Omitting the fixed coordinate $\pm1$ leaves a point $x$ of the cube $[-1,1]^r$ with $r=D-1$. Write $v(x)$ for the restored vector in its chart. Nonempty charts have a flag.

On each face of the boundary of $[-3,3]^r$, take the regular grid of mesh $\delta=1/m$ where $m$ is the smallest power of two with $m^2\ge 8D/g$. Include both endpoints on each axis. For $r=1$ the boundary consists of just two points. In each nonempty chart store at every grid site $z$ the integer
$$
b_z=\min_{x\ \rm seen}\left\lfloor m^2\|z-x\|^2\right\rfloor .
\tag{9}
$$
These summaries merge by pointwise minimum and update with no accumulating approximation error. Call $y$ possible if it lies in the chart cube and $m^2\|z-y\|^2\ge b_z$ at every site. Every observed point is possible.

**Support estimate.** For every unit $u$ in the chart's $r$ coordinates and every possible $y$,
$$
u^\top y\le\max_{x\ \rm seen} u^\top x + (r+1)\delta^2/4.
\tag{10}
$$
Follow the ray from $y$ along $u$ to the outer cube, say to $y+t u$ with $t\ge2$. There is a grid site $z=y+t u+e$ on that face with $\|e\|\le\sqrt r\,\delta$. Choose an observed minimizer of (9). Then
$$
\delta^2\ge\|z-x\|^2-\|z-y\|^2
\ge 2t\,u^\top(y-x)-\|e\|^2,
$$
by completing the square. This proves (10), including sites near edges.

For the full separator $u_*$ of norm one, all observed chart vectors satisfy $u_*^\top v(x)\ge\gamma$ since $\alpha\le1$. Apply (10) in the direction opposite to the free-coordinate component of $u_*$, or use the fixed coordinate alone if that component is zero. On all possible vectors the inner product is at least $g-D/(4m^2)$. Hence a rational $d$ with $\|d\|\le2$ exists such that
$$
d^\top v(y)\ge g/2
\tag{11}
$$
for every possible vector obtained by charting a nonzero input from the finite alphabet in a nonempty chart. Round $u_*$ componentwise within $g/(8D)$. We can find a suitable $d$ by enumerating this rational grid and the finite input alphabet, testing (9) and (11). We need no continuous feasibility oracle. In particular
$$
Y=4D d/g^2
$$
has margin at least two on every actual row since $\alpha\ge\gamma/\sqrt D$. Also $\|Y\|\le H=8D/g^2$. Compute the summaries including the current task before this search.

### Bit cost of the table

For $r\ge2$, take parallel grid lines on each face. Along a line write the entries as $b_0,\dots,b_{6m}$. The unrounded squared distance to any fixed input, in the units of (9), is a quadratic in the integer index with leading coefficient one. Minimizing over inputs and rounding down gives
$$
|b_{i+1}-b_i|\le 8m+2,\qquad
b_{i+1}-2b_i+b_{i-1}\le4 .
\tag{12}
$$
For the first bound compare at the two neighboring minimizers and use that the coordinate difference is at most four. For the second use a minimizer at the middle site for both neighbors. Its second difference is two before rounding and middle-site rounding can add less than two.

The sum of the positive second differences is $O(m)$. Their signed sum telescopes to the difference of two first differences, also $O(m)$. Hence the sum of their absolute values is $O(m)$. Write the initial value and first difference in $O_D(\log(2m))$ bits, then every second difference by a sign bit and a unary magnitude. This costs $O_D(m)$ bits per line, so $O_D(m^{r-1})$ bits altogether. Use two buffers and decode and re-encode in order to update. With $r=1$ the two entries cost $O_D(\log(2m))=O_D(b)$ bits. These tables store no raw examples. With $D=1$ there are only two signs and the minimum absolute size needs $O(b)$ bits.

## 6. Keeping the projection itself at finite precision

Using a robust separator in (5) on every update without controlling denominators would leave a hole in a bit bound. We give a rounding rule that still produces an **exact** projection. It uses $O_D(b)$ extra bits. This is a space result, with no claim of optimizing the condition number at the same time.

Let $N$ be a power of two bounding the number of distinct possible signed rows, for example $N=2^{D(b+2)}$. Set $\xi=1/(16N)$. There can be at most $N$ tasks requiring a change, since a violated row has never been seen. The incoming $w$ is feasible for all past rows by induction. Let $m_0$ be its smallest margin on the current task.

* For $m_0\ge1$, retain $w$.
* For $1-\xi\le m_0<1$, use $w/m_0$. All past margins increase, and a violated row is tight. Implement by (2). Keep the ray of $w$ unchanged. If $w$ is a multiple of a stored rational vector $v$, the output can be stored as $v/\min_{\rm current} a^\top v$. This does not compound the denominators.
* For $m_0<1-\xi$, round $w$ to a fixed grid point $q$ within Euclidean distance $\zeta=\xi/(16H)$ using $O_D(b)$ fractional bits. Move from $q$ towards $Y$ from §5 until the current task is first feasible, giving $w'=(1-\lambda)q+\lambda Y$. Use $w'$ as the new stored ray and predictor.

In the last case a current row has margin below $1-\xi/2$ at $q$ and at most $H$ at $Y$. Thus
$$
\lambda\ge \frac{\xi/2}{H-1+\xi/2}\ge \frac{\xi}{2H}.
$$
Indeed the required fraction for that row is its deficit divided by the deficit plus the excess at $Y$. Every old or current row feasible at the original $w$ has final margin at least $(1-\lambda)(1-\zeta)+2\lambda>1$. At least one current row is tight, and it was violated at $w$. Formula (2) applied to **$w'-w$** therefore implements this point using the original center. Rounding did not replace the center of the optimization problem.

To check the bit count, a large update sends the norm to at most $\max(\|w\|+\zeta,H)$. The small updates have total expansion factor at most $(1-\xi)^{-N}\le2$. Thus all norms are at most $2(H+N\zeta)$, and their integer parts require only $O_D(b)$ bits. Each large update uses a bounded number, depending only on $D$, of rational operations on $q,Y$ and the last tight input row to specify the new ray. Finding that row only takes a running maximum of rational fractions. With the small-update representation this bounds the bit lengths of the stored vectors, exact increments and entries of (2) by $O_D(b)$ indefinitely. Finite grid searches, counters and individual arithmetic operations in §5 obey the same bit bound. The algorithm may rescan the current task and only the current task. In dimension one one simply retains the sign and projects to the reciprocal threshold of the smallest absolute input seen.

This proves (4). Neither the factor $D$ in the exponent nor the precision qualification can be suppressed when interpreting a claim of $O(D^2)$ memory. For example, holding dimension three fixed, even words of $O(\log n)$ bits would require $\Omega(n/\log n)$ words in the example of §4.

## 7. A path algorithm for the early-stopping limit

We turn to the second problem. Take unregularized continuous gradient flow of the **sum** of exponential or logistic example losses. Stop each task at the first loss at most $\varepsilon=e^{-R}$, skipping a task whose loss already meets the tolerance. The starting predictor is the preceding endpoint, initially zero. Set $x=w/R$. Using a mean instead changes the level as discussed below.

**Theorem 3.** For each fixed finite stream, the scaled endpoint on every task tends to the result of the following deterministic algorithm. The unscaled direction tends to that of this result.

1. Start each task at the preceding limiting endpoint $v$. In the exponential case take the list $\mathcal B$ of its signed rows. In the logistic case use all sums $b_I=\sum_{i\in I}a_i$ over **nonempty** subsets of the current index set.
2. At $v$ let $m(v)=\min_{b\in\mathcal B}b^\top v$. If $m(v)\ge1$, return $v$. Otherwise take $g$ to be the minimum-norm point in the convex hull of the minimizing rows.
3. Travel at constant velocity $g$ until $m=1$ or another row joins the lower envelope. In the latter case recompute $g$. Return at the first attainment of one.

This is a finite algorithm on the input vectors. The logistic list need never be materialized. While any margins are negative, include **all** negatively scored rows in the sum, include none of the positive rows and optionally add rows at zero. Their convex hull uses independent coefficients in $[0,1]$ on the zero rows. With every margin strictly positive, just the minimum singleton rows compete. At minimum zero without negatives, the convex hull of nonempty sums of the zero rows has the same nearest point as the hull of their singletons. Indeed a combination of sums is a nonnegative combination with total coefficient at least one and can only get shorter on dividing by the total. Separability excludes zero.

[Xiao and Jia, Proposition 1 and Theorem 2](https://arxiv.org/pdf/2610.04142v2#page=6) give a two-stage ideal path for large-initialization logistic gradient descent, with path approximation bounds. The geometric logistic path here agrees with theirs for equal weights up to time change. Their correction stage projects onto a sum with optional zero-margin rows. Their positive-margin stage uses the convex hull rule. We use a single exact loss transform for continuous flow, compare the **stopped** maps across an arbitrary stream, also solve the exponential case from negative margins, and characterize when each endpoint map equals projection. [Jung, Cho and Yun](https://arxiv.org/abs/2504.12712) study a different regime with a fixed update budget and repeated tasks.

### Why this path

Use all indices in $\mathcal B$ with multiplicity. The logistic identity
$$
\exp\left(\sum_i\log(1+e^{-R a_i^\top x})\right)-1
=\sum_{\varnothing\ne I}\exp(-R b_I^\top x)
\tag{13}
$$
turns the two problems into the same one. Define
$$
F_R(x)=R^{-1}\log\sum_{b\in\mathcal B} e^{-R b^\top x},\qquad
F(x)=-m(x).
$$
For the exponential loss this is a scaled log of the loss. For logistic use (13) and then take the scaled log. The transforms have strictly positive derivative, so after a positive time change, including the predictor rescaling, the exact path is
$$
\dot x=-\nabla F_R(x)=\sum_b P_x(b)b,\qquad
P_x(b)=\frac{e^{-R b^\top x}}{\sum_c e^{-R c^\top x}} .
\tag{14}
$$
The stopping level $F_R\le -1+\delta_R$ has $\delta_R=0$ for the exponential and
$$
\delta_R=R^{-1}\log((e^\varepsilon-1)/\varepsilon)\in[0,\varepsilon/R]
$$
for the logistic. These time changes concern the path and endpoint, not physical running time. For any finite $R$ the pre-stop trajectory in (14) is bounded and traversed in finite time as shown below, so the original flow also reaches the target in finite time.

The limiting path is the negative subgradient flow of the convex function $F$ up to $F\le-1$. At a minimizing face, $b^\top g\ge\|g\|^2$ for every active row. Equality holds on all rows used with positive coefficient in $g$. Thus along the ray the minimum increases at rate $\|g\|^2$. Rows leaving immediately have strictly larger slope and cannot interfere on this segment. When an inactive row first catches the minimum from above, its slope is strictly smaller. The old $g$ still lies in the new hull but now violates its minimum-norm condition. Hence the speed strictly drops. There are finitely many faces and speeds, so this gives a piecewise linear solution, including all ties. Taking a unit common separator with minimum margin $\gamma>0$, every listed row, including every nonempty sum, has inner product at least $\gamma$ with it. Thus each speed is at least $\gamma$, and for (14) the objective decreases at speed at least $\gamma^2$ in absolute value as well. Both reach their targets. On positive margins the condition $m\ge1$ means exactly $v\in W_t$.

Continuing each path by rest after hitting makes it a subgradient flow of a convex function, respectively
$$
(F_R+1-\delta_R)_+,\qquad (F+1)_+ .
\tag{15}
$$
At equality zero is an admissible subgradient. Monotonicity of subgradients makes the distance of any two trajectories for the same function nonincreasing. This proves uniqueness and nonexpansiveness of the endpoint maps, denoted $E_R$ and $E$. In particular each limiting step is a nonexpansive retraction onto $W_t$. It need not be an orthogonal projection. The quantitative comparison below proves convergence and therefore Theorem 3. Every limiting endpoint is nonzero since its task is satisfied.

## 8. A sharp bound uniform over arbitrarily many tasks

Let $n$ bound the number of examples per task, and suppose a unit $u$ satisfies $a^\top u\ge\gamma>0$ throughout the stream. Compare the scaled stopped endpoints $x_t$ and polygonal endpoints $v_t$, both initialized at zero.

**Theorem 4.** For $R\ge\max(2,\log(2n))$,
$$
\sup_t\|x_t-v_t\|\ \le\
\frac1\gamma\sqrt{\frac{8(\log n+2)}R}.
\tag{16}
$$
Both losses may be interleaved. For $n\ge2$ the order $\gamma^{-1}\sqrt{\log n/R}$ is sharp over data, already in two dimensions. For arbitrary $n$ the upper bound uses $\gamma$ alone for the geometry. With an additional unit input norm cap the matching construction works for $0<\gamma\le1/2$.

**Proof.** Run the two paths of each task on the clocks in (14) and Step 3, starting together and keeping the earlier finisher stationary until both are done. Write $x,y$ for their current positions. The point $2u/\gamma$ meets both stopping tests on every task since both original losses there are at most $n e^{-2R}$. By (15) neither distance to this point increases. Both paths therefore stay within norm $4/\gamma$.

At an active exact time let $P=P_x$ and let $A$ be the expected number of original rows in the sampled sum, one in the exponential case. At rest put $A=0$. At an active ideal time let $Q$ be a distribution on the minimizing rows giving the selected velocity, and let $J$ equal one then and zero at rest. We have
$$
u^\top\dot x\ge\gamma A,\qquad u^\top\dot y\ge\gamma J.
$$
Consequently $\int A$ and $\int J$ over **all** tasks are each bounded by $4/\gamma^2$ by telescoping. This is the reason we can afford many short tasks.

Write $f_b(z)=-b^\top z$. When both are moving,
$$
\begin{aligned}
\frac{d}{dt}\frac{\|x-y\|^2}2
&=\mathbb E_P[f_b(y)-f_b(x)]+\mathbb E_Q[f_b(x)-f_b(y)]\\
&\le F(x)-\mathbb E_P f_b(x)\le \mathcal H(P)/R,
\end{aligned}
$$
where $\mathcal H(P)$ is Shannon entropy in nats, using $F_R(x)=\mathbb E_P f_b(x)+\mathcal H(P)/R$. When only $x$ moves, use $F(y)\le-1$ and $F_R(x)\ge-1$ for the same final bound. When only $y$ moves, use $F(x)\le F_R(x)\le-1+\delta_R$ and $F(y)\ge-1$ for an upper bound of $\delta_R$.

The logistic list has exponentially many entries. Its entropy is still at most $A(1+\log n)$ while moving. Represent the chosen subset by its inclusion indicators, of probabilities $p_i$. By subadditivity, the bound $-(1-p)\log(1-p)\le p$ and concavity,
$$
\mathcal H(P)\le\sum_i p_i(1-\log p_i)
\le A(1+\log(n/A))\le A(1+\log n).
$$
Here $A=\sum_i p_i\ge1$. The same bound holds for the singleton list. Integrating the derivative inequality with $\delta_R\le1/R$ proves (16) on each finite prefix, hence uniformly.

**Matching data.** In unscaled feature units take one row $(1,0)$ and $n-1$ distinct rows $(1+d_i,\theta)$ with
$$
\theta=\sqrt{\log n/R},\qquad 0<d_i\le1/R.
$$
First use these rows without the factor $\gamma$. The hard path from zero goes straight to $(1,0)$. Write $(X,Y)$ for the scaled smooth path. While $0\le X\le1/2$ it cannot have stopped, by the first loss term alone. Also $0\le Y\le\theta X$ from the update directions. For each other row the ratio of its gradient coefficient to the first is at least
$$
\tfrac12 e^{-R(d_i X+\theta Y)}\ge e^{-1/2}/(2\sqrt n)
$$
for either loss, since $1/(1+e^z)$ lies between $e^{-z}/2$ and $e^{-z}$ for $z\ge0$. Their summed ratio is bounded below by an absolute positive constant. Dividing the second velocity by the first gives $dY/dX\ge c\theta$ with an absolute $c>0$. After $X=1/2$, $Y$ cannot decrease. This proves the lower bound. Multiplying every row by $\gamma$ divides both positions by $\gamma$ and gives the promised joint margin. These rows have norm at most one for $\gamma\le1/2$. If two or more tasks are required, the discrepancy is already present at the first endpoint.

## 9. The sharper fixed-data rate

**Theorem 5.** For a fixed finite stream, including repeated or linearly dependent rows,
$$
\max_t\|x_t-v_t\|=O_{\rm data}(\log(2+R)/R).
\tag{17}
$$
If on every positive-duration segment the selected velocity is in the relative interior of the convex hull of the rows tied throughout its interior, the bound improves to $O_{\rm data}(1/R)$. The same orders hold after normalizing the predictors to unit norm. The logarithm in (17) is necessary in general.

For comparison, [Xiao and Jia, Theorem 2](https://arxiv.org/pdf/2610.04142v2#page=7) already obtain a $\log(2+R)/R$ tracking term for fixed data in logistic gradient descent under their step-size condition (8), together with a term for initialization error. They compare the interpolated path over a fixed window. Here we prove (17) directly for the two continuous flows with a loss-level stop, isolate the faster case and exhibit matching data. For one task start the two maps at the same fixed $v$. It suffices to bound their endpoint difference at this point, since the exact endpoint map is nonexpansive and the stream has fixed length.

Consider an open interval of one polygonal segment, with path $y(t)$, velocity $g$ and tied list $I$. Let $J$ consist of the indices in the smallest face of $\operatorname{conv}\{b_i:i\in I\}$ containing $g$. There is a vector $h$ with constant $h^\top b_i$ on $J$ and values at least one higher on $I\setminus J$. This is exposure of a face of a polytope. Use $h=0$ if $J=I$. There is also a vector $\lambda$ with
$$
g=\frac{\sum_{i\in J} e^{-\lambda^\top b_i} b_i}{\sum_{i\in J}e^{-\lambda^\top b_i}}.
$$
Indeed minimize $\log\sum_{i\in J}\exp(-z^\top(b_i-g))$ on the span of the differences $b_i-g$. By relative interior, the convex hull of the differences contains a relative ball around zero. This objective grows at least linearly with $\|z\|$ on the span. Its first-order condition gives the formula. The zero-dimensional case is immediate.

Compare the unrestricted smooth flow to the translated segment
$$
\tilde y(t)=y(t)+(\lambda+2h\log R)/R.
$$
Conditional on $J$, the velocity average at this point is exactly $g$. The other tied rows have probability $O(R^{-2})$. Each untied row has an affine gap $\Delta_i(t)=b_i^\top y(t)-m(y(t))>0$ on the open segment. Its probability is at most $\min(1,C R^C e^{-R\Delta_i(t)})$ for a data-dependent constant. The integral on the segment is $O(\log R/R)$. For a constant positive gap this is immediate. For a nonconstant gap integrate in the gap coordinate, splitting at $(C+1)\log R/R$. If $h=0$ the prefactor is bounded independently of $R$, giving $O(1/R)$ directly. Thus the integrated norm of the velocity residual on the translated segment has the claimed order.

For a smooth solution $x$ of (14), monotonicity of $\nabla F_R$ gives
$$
\|x(t)-\tilde y(t)\|\le\|x(t_0)-\tilde y(t_0)\|
+\int_{t_0}^{t}\|\dot{\tilde y}(s)+\nabla F_R(\tilde y(s))\|\,ds .
$$
Differentiate the squared distance and apply Cauchy–Schwarz, or regularize the norm by adding a positive constant under its square root and then let it decrease to zero. Return to $y$ at the two ends of each segment. Finitely many such comparisons prove the uniform path estimate up to the ideal stopping time, with the smooth flow continued if it stopped earlier.

If $v\notin W_t$, a fixed positive deficit makes the exact stopping time positive for large $R$. At the ideal stopping time the smooth objective differs from its threshold by at most the path error times $\max_i\|b_i\|$, plus $O_{\rm data}(1/R)$ by log-sum-exp. Its decrease rate is at least $\gamma^2$ and the path speed is bounded by $\max_i\|b_i\|$. This transfers the estimate to the stopped endpoint. For $v\in W_t$, any excess smooth objective is already $O_{\rm data}(1/R)$ and the same argument applies. Finally, normalization is Lipschitz away from zero.

For sharpness take fixed rows $(1,0),(1,1)$ from zero. The ideal endpoint is $(1,0)$. For the exponential loss in **unscaled** coordinates $(X,Y)$ one has $dY/dX=1/(1+e^Y)$, giving $Y+e^Y=1+X$. At stopping $X=R+O(1)$, so $Y\sim\log R$. For logistic, the ratio of the two score coefficients lies between $e^{-Y}/2$ and $2e^{-Y}$ on the nonnegative quadrant. Consequently $d(e^Y)/dX$ is bounded above and below by positive constants, again $X=R+O(1)$ and $Y=\log R+O(1)$. Both the scaled position and the direction have errors of order $\log R/R$.

For means of losses, multiply the stopping tolerance for the sum by the task size $n_t$. This changes $\delta_R$ to $\log(n_t)/R$ or to a value between it and $(\log(n_t)+n_t\varepsilon)/R$. The same proof gives (17), and (16) with a changed absolute constant when $R\ge\max(2,\log(2n))$. The uniform lower example also works for means, restricting its initial travel to $X\le1/4$ when $\log n\le R/2$ and $R$ is sufficiently large. The sum convention is used in the rest of the paper.

## 10. Exactly when early stopping agrees with projection

For a given task write $P(v)$ for the Euclidean projection on its unit-margin polyhedron. For either loss the endpoint $y=E(v)$ agrees with $P(v)$ exactly when
$$
y-v\ \in\ \operatorname{cone}\{a_i:a_i^\top y=1\}.
\tag{18}
$$
This follows from the projection condition with identity metric. It compares the two rules at the **same** starting point. For an entire sequence compare the first step of possible disagreement, or compute both recursions for subsequent comparisons. When the start is infeasible both endpoints have minimum margin one, so directional agreement here is equivalent to equality.

**Theorem 6.** Suppose the rows of the task are linearly independent, with Gram matrix $K$. The following tests characterize agreement at **every** starting point.

* For exponential loss, the exact condition is
$$
K_{II}^{-1}\mathbf1\ge0\quad\text{for every nonempty subset }I.
\tag{19}
$$
* For logistic loss, the exact condition is $K_{ij}\le0$ for all distinct $i,j$.

The matrix expression in (19) is related to the positive cone condition of [Efron et al., Eq. (4.11)](https://arxiv.org/pdf/math/0406456#page=20) for least angle regression. Here we use the fixed signed rows, allow equality, and ask for a characterization of **stopped classifier flow**. For instance two distinct unit rows with positive inner product strictly below one satisfy the exponential test and fail the logistic one.

For the exponential rule, take the active set $I$. The minimum-norm point of the affine hull has coefficients $K_{II}^{-1}\mathbf1/(\mathbf1^\top K_{II}^{-1}\mathbf1)$. Under (19) they are feasible convex coefficients. Thus every active score increases at the same rate. No row that contributes to the displacement can drop out before the end. This proves (18).

Conversely, if (19) fails, for some set $I$ the minimum-norm convex combination $g$ has a strict inequality $a_j^\top g>\|g\|^2$ for some $j\in I$. Otherwise the affine solution would be feasible. Start with all margins on $I$ equal to $1/2$ and all others so high that they cannot intervene during the straight segment to minimum one. The prescribed margins are possible by row independence. At the endpoint row $j$ has strict slack. Perturb its starting score alone slightly downwards. Nonexpansiveness keeps its final slack strict. But now it is the unique minimum initially and receives a positive coefficient for a positive time. All subsequent displacement coefficients are nonnegative. By independence this contradicts (18). These starts can also be produced by a preceding singleton row $v/\|v\|^2$, since all the current scores at $v$ are positive.

For logistic loss assume nonpositive cross terms. Every principal inverse is nonnegative. To see this, if $Kz\ge0$ and $z=z_+-z_-$ with nonzero nonnegative negative part, then $z_-^\top K z_+\le0$ and $z_-^\top K z_->0$, a contradiction on multiplying the inequality by $z_-^\top$. The proof applies to principal matrices. During the negative-margin phase a row with positive margin has coefficient zero and its score cannot increase. A row at or below zero therefore cannot become strictly positive during that phase. This follows by integrating over any open interval of positivity. At entry to nonnegative margins every row that has contributed is consequently at zero. The rest of the path is covered by (19).

If $a_i^\top a_j>0$, start with scores $-M$ on $i$ and $-1$ on $j$, with all other scores sufficiently high. For large $M$ the path starts along $a_i+a_j$ and $j$ reaches zero first, at time $1/(K_{jj}+K_{ij})$. It then continues along $a_i$ alone, since this gives the minimal velocity at the zero tie and sends $j$ into the positive region. By the time $i$ reaches zero, the score on $j$ exceeds one for large $M$. It keeps increasing until $i$ reaches one. Take the other initial margins large enough to stay strictly above one throughout these finite segments. Again $j$ has contributed but is slack at the end. Independence contradicts (18). Such a start is compatible with a jointly separable singleton prefix. Prescribe strictly positive scores for a new vector $u$ on all task rows and require $v^\top u>0$. If $v$ has a component off the row span this is immediate. Otherwise write $v$ in the row basis. With only two rows the coefficient of $a_j$ is $(M K_{ij}-K_{ii})/(K_{ii}K_{jj}-K_{ij}^2)>0$. With additional rows we may choose their initial margins so large that the row-basis coefficient vector has a positive entry. Indeed for a fixed vector of large positive common scores on the remaining block, the sum of the corresponding coefficients grows linearly with positive slope, by positive definiteness of the inverse principal **block of the full inverse**. Give a positive-coefficient row sufficiently large score in $u$. Thus a common separator exists for the task and $v/\|v\|^2$.

For dependent rows (18) still gives an exact pointwise test. Universal agreement can also be decided by finite linear feasibility for rational data. Enumerate the possible sequences of active sets of the polygonal algorithm. Each set fixes a rational velocity, computable by enumerating independent supports and checking the projection inequalities. Segment times are affine in the starting position on each branch since the slopes are fixed. Tests for initial ties, immediately leaving rows, the next collision, and stopping are linear equalities and inequalities, including strict inequalities. Finitely many choices suffice by the speed decrease. At each terminal branch partition further by the tight rows. The normal cone in (18) is then fixed and polyhedral, and the displacement is affine. Convert the cone to finitely many halfspaces and test for a violation on the branch. This procedure also covers coincident rows and stopping exactly at a collision.

## 11. The comparator really is weak regularization

For completeness we give a direct linear argument, including degenerate supports. At each task minimize the exponential or logistic sum plus $\lambda\|w-w_{\rm prev}\|_B^2/2$ for a fixed positive definite matrix for that task, with the same $\lambda$ across a fixed finite stream. The scaled outputs with $R=\log(1/\lambda)$ differ from the corresponding weighted projection recursion by $O_{\rm data,B}(\log(2+R)/R)$. This includes the identity comparator in §10. The metrics in this statement are fixed as $\lambda$ varies. We make no interchange of limits with an adaptive discontinuous estimator of the metric. Compare [Evron et al., Theorem 5.4](https://arxiv.org/pdf/2306.03534v1#page=8) and the homogeneous-network setting of [Schliserman et al., Theorem 1](https://arxiv.org/pdf/2606.30559v1#page=5).

Let $x$ and $v$ be the new and previous scaled predictors. Divide the objective by $\lambda R^2$. Comparison with any fixed feasible predictor in scaled coordinates bounds $\|x-v\|_B$ uniformly whenever $v$ stays bounded, since its scaled loss is at most $n/R^2$. This inductively bounds all positions. Stationarity takes the form
$$
B(x-v)=\sum_i\beta_i a_i,\qquad
\beta_i=\frac{q_i}{\lambda R},
$$
where $q_i$ equals $e^{-Ra_i^\top x}$ or $1/(1+e^{Ra_i^\top x})$. Pair with a strict separator to get $\sum_i\beta_i=O(1)$. Thus all margins are at least $1-\log(CR)/R$ for large $R$, by inverting the two expressions for $q_i$. Discard terms of margin above $1+2\log R/R$. Their coefficients are $O(R^{-3})$. Put $v'=v+B^{-1}\sum_{\rm discarded}\beta_i a_i$. Set the right-hand sides of the retained inequalities to their realized margins and leave the others at one. Then $x$ is exactly the projection of $v'$ for these changed inequalities by (1).

For fixed rows and fixed $B$, projection is Lipschitz jointly in the center and right-hand sides here. Indeed every right-hand side is feasible by scaling the strict separator. In (1) reduce to an independent subset of tight normals by eliminating linear dependences from the conic combination. For each such subset $I$ with row matrix $A_I$, the candidate projection for center $z$ and targets $r$ is
$$
z+B^{-1}A_I^\top(A_I B^{-1}A_I^\top)^{-1}(r_I-A_I z).
$$
Use $z$ for the empty set. The multiplier and feasibility tests are linear inequalities. These finitely many affine formulas agree on overlapping validity regions by uniqueness. Subdivide any input segment at the region changes and use the largest linear-part norm. This proves the Lipschitz claim. The center perturbation and right-hand side estimates now give the rate by induction.

## 12. Forgetting, with exact witnesses

Use the forgetting score of [Evron et al., Definition 4.1](https://arxiv.org/pdf/2306.03534v1#page=4). Let $p_t$ denote the sequential Euclidean projections, $v_t$ the polygonal endpoints, and
$$
d_i(z)=\big(1-\min_{a\in S_i}a^\top z\big)_+,\qquad
F_i(z)=d_i(z)^2.
$$
Here $S_i$ denotes signed rows. At task $t$ the limiting early-minus-weak forgetting gap on task $i\le t$ is exactly
$$
\big(d_i(v_t)-d_i(p_t)\big)\big(d_i(v_t)+d_i(p_t)\big).
\tag{20}
$$
All terms are computable by the finite procedures in §§7 and 11. For finite $\varepsilon,\lambda$ evaluate both predictors in their respective scaled coordinates. The error in (20) is bounded by the sum, over the two endpoint approximations $z$ with position error $e$, of
$$
A_i e\big(2d_i(z)+A_i e\big),\qquad A_i=\max_{a\in S_i}\|a\|.
$$
Indeed the hinge deficit is $A_i$-Lipschitz. This gives $O_{\rm data}(\log(2+R)/R)$ error on any fixed finite stream when $\lambda=\varepsilon=e^{-R}$, and quadratic dependence on the position error for a zero deficit. Maximum and average forgetting follow by applying their respective operations to the lists of scores. For classification accuracy, strict signs of the computed limiting margins transfer for small enough tolerances. Zero limiting margins require a finer analysis.

### Reconstructing Figure 6

For the first task $c=(10,1)$ and second rows $a=(-10,1)$ and $b=(-15,1/2)$ in [Figure 6](https://arxiv.org/pdf/2306.03534v1#page=9), the common first endpoint is $c/101$. The source illustrates disagreement numerically with normalized gradient descent. The following are the continuous-flow and projection limits, with angles measured counterclockwise from the positive first axis.

| Rule | Second endpoint | Angle | Margin on the first task |
| --- | --- | --- | --- |
| Weak Euclidean regularization | $(-990,301)/10201$ | $163.089^\circ$ | $-9599/10201$ |
| Exponential stopping | $(-298030,69799)/3050099$ | $166.819^\circ$ | $-2910501/3050099$ |
| Logistic stopping | $(-149517050,39029297)/1534199797$ | $165.370^\circ$ | $-1456141203/1534199797$ |

For the projection, move along $a$ to its boundary. The $b$ constraint is slack there. For the exponential flow the initial difference of the scores of $a,b$ is $1/2$, and the closing rate along $b$ is $299/4$. Travel along $b$ for $2/299$ and then along $a$ to the end since $a^\top b>\|a\|^2$. For logistic, first travel along $a+b$ for $198/50803$ until $a$ reaches zero. Then travel along $b$ for $3200/15190097$, passing through zero and continuing to the tie with $a$. Finish along $a$. Formula (20) now yields distinct forgetting scores even as both tolerances vanish.

### The gap can favor either method

In three dimensions take $v=(0,1/2,1)$. Start with row $v/\|v\|^2$, then a probe row $r$ strictly satisfied at $v$, then $a=(1,0,0), b=(2,-1,0)$. The probe update is skipped in the limit. Both loss paths travel along $b$ for $1/6$, then $a$ until the first coordinate reaches one. The projection uses only $a$. Thus
$$
p=(1,1/2,1),\qquad y=(1,1/3,1).
$$
For any $M>0$, write $l=6(M+2)$. Use either of the following probes.

| Probe | $r^\top v$ | $r^\top p$ | $r^\top y$ |
| --- | --- | --- | --- |
| $(-l,l,2+l/2)$ | $2+l$ | $2$ | $-M$ |
| $(-M-2,-l,2+l/2)$ | $2$ | $-M$ | $2$ |

The joint separator may have first coordinate one, second coordinate zero and sufficiently large positive third coordinate. Thus (20) equals $(1+M)^2$ or its negative on the probe, and the probe's predicted label reverses. The lack of a uniform bound here permits unbounded feature norms. The two new rows already have unit-scale norms. A singleton task can always be represented by two distinct labeled points $(a,+1),(-a,-1)$ with identical signed rows. Duplicating the entire task preserves the limiting paths for either loss. Thus the construction also works with at least two labeled examples in every task.

## 13. Recurring tasks and the order of limits

Take a fixed finite family and let every task be visited infinitely often, in any order. Use a fixed choice of loss per task and let $A$ bound the row norms. In the proof of (16), $\|\dot x\|\le A\mathbb E_P |I|$ before stopping. The ideal velocity obeys the same bound with its own mixture of active subsets. The inner product with $u$ dominates $\gamma$ times the respective mean cardinality in both cases. Telescoping therefore gives total length at most $4A/\gamma^2$ for each entire path. Both sequences converge. Each limit satisfies every corresponding stopping test by recurrence and closedness. Taking the infinite-time limit in (16) shows
$$
\lim_{R\to\infty}\lim_{t\to\infty}x_t
=\lim_{t\to\infty}\lim_{R\to\infty}x_t
=\lim_{t\to\infty}v_t\in\bigcap_i W_i .
\tag{21}
$$
The limiting selection need not minimize norm over the intersection. For example the singleton tasks with rows $(1,0)$ then $(2,1)$ leave the first solution unchanged. Reversing the order first projects to $(2/5,1/5)$ and then to $(1,1/5)$, also a common solution. Neither order requires any further movement on the limiting paths.

A rate for the polygonal process follows under bounded revisit times. Suppose every block of $k$ steps covers the family, let $B$ bound the norms of the listed vectors in Step 1 of §7, and write $D(z)$ for Euclidean distance to $\bigcap_i W_i$. For one block from $z$ to $z'$,
$$
D(z')^2\le \left(1-\frac{\gamma^2}{B^2(1+A\sqrt k/\gamma)^2}\right)D(z)^2.
\tag{22}
$$
Indeed during a visit, let $d=(1-m)_+$ and let $d_j$ denote its starting value on visit $j$ of this block. Each listed row has margin at least one on any joint solution $q$. Hence $d\|v-q\|^2/dt\le-2d$ along the active path, while $-\dot d=\|\dot v\|^2$ lies in $[\gamma^2,B^2]$. The squared distance drops by at least $d_j^2/B^2$ and travel is at most $d_j/\gamma$. For $S=\sum_{j=1}^k d_j^2$, every original row at the block start has deficit at most $\sqrt S + A\sqrt{kS}/\gamma$, by considering its next visit. Moving in direction $u$ by this bound divided by $\gamma$ reaches the intersection. Use this upper bound on $D(z)$ and telescope from a closest joint point to obtain (22). In particular each forgetting score is bounded by $A^2D^2$ and decays geometrically in completed blocks.

These conclusions apply to stopping at a specified loss level on finite separable tasks. Constant update budgets, single stochastic gradients, time-varying feature maps and nonseparable training change the problem. The bit bound in (4) is for retained state and a known margin scale. It does not assert fast computation, a sharp joint bound on space and condition number, or a small-memory implementation of the ideal paths.
