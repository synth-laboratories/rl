# Mean payoff and robust tropical feasibility

**Yes for both questions.** [OpenAI, Strongly polynomial linear programming, Theorem 11 and Corollary 12](https://mathcommunity.github.io/oai-math-revised/papers/Strongly-polynomial-linear-programming-November-24-2026/paper.pdf#page=42) already give deterministic strongly polynomial algorithms for deterministic mean-payoff games and ordinary tropical feasibility. They appeared on November 24, 2026. [Comin](https://arxiv.org/abs/2612.09645) subsequently gave explicit polynomial bounds. This conclusion uses no assumption about the existence of an efficient tropical pivot rule.

We study an algorithmic extension with robust constraints. The same finite vector must satisfy the tropical inequalities for every setting of shared, continuously varying coefficients. For a bounded polyhedron of uncertainty and affine coefficients, one can compute the best common margin, a maximizing vector, and a matching obstruction of **at most $n$ scenarios** for $n$ coordinates. The number $n$ is sharp. The step bound is polynomial in the dimensions and the binary size of the slope and constraint matrices, independent of the sizes of all offsets and right-hand sides. We give a reduction explaining the qualification on slopes. Even one interval parameter with unrestricted slopes suffices to express arbitrary rational discounted turn-based stochastic games.

## 1. The frozen questions

The game is finite with a legal move at each vertex. For integer edge rewards take one deterministic outcome per action and ordinary unweighted mean payoff in [Theorem 11, pp. 42–43](https://mathcommunity.github.io/oai-math-revised/papers/Strongly-polynomial-linear-programming-November-24-2026/paper.pdf#page=42). Compute the values and the two optimal positional policies. Test the specified coordinate against zero, including equality on the winning side. The theorem covers the pathwise liminf against pure strategies. A fixed positional policy against arbitrary choices on a deterministic graph gives the same guarantee even path by path, since any particular path consistent with it can be produced by pure choices. The number of steps is polynomial in vertices and edges. Polynomial intermediate bit sizes give polynomial time in $n,m,\log(2+W)$ on the stated integer input.

Tropical feasibility has two conventions. A solution with all coordinates finite requires all corresponding starts to work. One specified nonnegative game state naturally corresponds to finiteness of one designated coordinate, with other coordinates allowed to be negative infinity. The reductions in [Akian, Gaubert and Guterman](https://arxiv.org/pdf/0912.2462v3#page=13) and [OpenAI, Corollary 12](https://mathcommunity.github.io/oai-math-revised/papers/Strongly-polynomial-linear-programming-November-24-2026/paper.pdf#page=50) make this distinction. The latter algorithm returns a solution simultaneously finite wherever possible. Testing whether every entry is finite answers the stated all-finite question. [Allamigeon, Benchimol, Gaubert and Joswig](https://arxiv.org/abs/1308.0454) motivate the earlier tropical simplex route.

For clarity, after splitting left maxima and omitting missing terms the constraints have the form
\[
  x_i\le\max_{j\in J_{ia}}(w_{iaj}+x_j),\qquad a\in A_i.              \tag{1}
\]
For a row and finite left term $i$, subtract its coefficient from each finite right term. A missing left side is vacuous, and an empty right side with a finite left term precludes a finite solution. Min chooses $a$, Max then chooses $j$. A feasible vector gives Max a positional reply with $w_{iaj}\ge x_i-x_j$. The sum telescopes. Conversely, if Max can guarantee nonnegative mean from all coordinates, fix a simultaneous optimal positional reply. Every directed cycle of the resulting graph has nonnegative total reward. Min could otherwise start on the cycle and repeat it. For each start take the minimum weight of a walk, allowing length zero. Removing cycles shows that a simple walk suffices. Prefixing a minimizing walk by a legal move proves (1) with that reply. Dynamic programming to length $n-1$ computes the vector. This proof works in units of completed rounds. Splitting a round into two edges with rewards zero and $w_{iaj}$ divides the mean by two and preserves its sign. An unconstrained coordinate can be given a zero self-loop for this test.

## 2. One vector for all models

Suppose $A_i$ and $J_{ia}$ are nonempty and the shared uncertainty set
\[
     Z=\{z\in\mathbb R^k:Cz\le b\}
\]
is nonempty and bounded. Use the convention $k=0$ for a singleton with no free parameters. Coefficients that are absent stay absent. Define the optimal margin
\[
 \lambda_*=\sup_{x\in\mathbb R^n}\,
    \min_{i,a,z\in Z}\left\{
      \max_{j\in J_{ia}}(w_{iaj}+D_{iaj}z+x_j)-x_i\right\}.            \tag{2}
\]
Here the minimum ranges over all triples with $a\in A_i$ and $z\in Z$. The rows may result from splitting differences of affine left and right terms. A nonnegative attained margin gives exactly a common finite solution. For a pure feasibility test an unconstrained coordinate may again receive a zero self-loop. Such a loop can cap a positive optimal margin at zero, so (2) uses the rows as specified.

The existence of a finite obstruction also follows from earlier spectral theory. We give the context below and construct it together with an attaining finite vector.

Let $F_{ia}(x)$ be the minimum over $z$ of the inner maximum without subtracting $x_i$. The common-vector requirement places both the row and the uncertainty under universal quantifiers. Their order can be exchanged. It does not let the vector adapt to the uncertainty. Dualizing the epigraph LP for a fixed row gives
\[
 F_{ia}(x)=\max_{(p,y)\in Q_{ia}}
    \left\{p^\top x+\sum_j p_j w_{iaj}-b^\top y\right\},\qquad
 Q_{ia}=\{p\in\Delta(J_{ia}),\ y\ge0:\ C^\top y+D_{ia}^\top p=0\}.    \tag{3}
\]
Vectors $p$ are padded by zeros outside $J_{ia}$. Indeed the coefficient of the epigraph variable vanishes exactly at unit total mass, and that of $z$ vanishes at the displayed equality. Feasibility and boundedness of the primal value follow from compactness. Strong duality gives attainment. A maximizing vertex exists because the dual feasible polyhedron is contained in an orthant. For every point mass $p=e_j$ there exists some feasible $y$ by duality for minimizing $D_{iaj}z$ over $Z$.

Write $q=(p,y)$ and $r_{ia}(q)=\sum_j p_jw_{iaj}-b^\top y$. For the algorithm we can impose $0\le y_\ell\le U$ in (3) with $U$ of polynomial bit length in the dimensions and the bit lengths of $C,D$ alone. Clear denominators in the defining equations of $Q_{ia}$ and include the normalization row. If there are at most $s$ columns and every resulting entry including the right side has magnitude at most $B\ge1$, a basic solution has coordinates at most $s!B^s$ by determinants. Use this bound for $U$. It keeps all vertices. It also keeps a lift of each $e_j$, by using a basic solution on that face. Henceforth $Q_{ia}$ denotes this bounded polytope. Every vertex, including those introduced by the cap, has polynomial bit length depending only on the same structural input.

## 3. Gain, bias and a finite obstruction

For $0<t<1$ let $V(t)$ solve
\[
 V_i(t)=\min_{a\in A_i}\max_{q\in Q_{ia}}
             \{r_{ia}(q)+(1-t)p^\top V(t)\}.                           \tag{4}
\]
This is a contraction with a unique solution. There are finitely many choices of a minimizing row $a_i$ and of a maximizing vertex $q_{ia}$ for **every** row. Some choice is optimal along a sequence $t\downarrow0$. Under fixed choices, writing $P,r$ for the selected stochastic matrix and reward vector, the value is
\[
             V(t)=(I-(1-t)P)^{-1}r .
\]
Every comparison of a selected action and a competitor has a rational function sign eventually constant near zero. It follows that the same choices work for all sufficiently small $t>0$. The bound $\|V(t)\|_\infty\le\|r\|_\infty/t$ gives the expansion
\[
             V(t)=g/t+h+O(t).
\]
Set $\lambda=\min_i g_i$ and $I=\{i:g_i=\lambda\}$.

For each selected reply $q_{ia}$ the score in (4) is at least $V_i$. Comparing leading coefficients gives $p^\top g\ge g_i$. In case of equality the constant coefficient gives $r_{ia}(q)+p^\top h-h_i\ge p^\top g=g_i$. Choose
\[
 L=\max\left(\{0\}\cup
   \left\{\frac{\lambda+h_i-r_{ia}(q_{ia})-p_{ia}^\top h}
                    {p_{ia}^\top g-g_i}:\ p_{ia}^\top g>g_i\right\}\right).
\]
The vector $x=h+Lg$ satisfies $r_{ia}(q_{ia})+p_{ia}^\top x\ge\lambda+x_i$ for every row. Formula (3) certifies the lower bound in (2) simultaneously at every $z$.

For $i\in I$ take the minimizing row $a_i$. Every reply in that row has score at most $V_i$ in (4). Thus $p^\top g\le g_i=\lambda$, forcing equality. Each $e_j$ has a feasible lift, so **every** $j\in J_{i a_i}$ belongs to $I$. Comparing constant coefficients gives
\[
              F_{i a_i}(h)\le h_i+\lambda.
\]
Choose $z_i\in Z$ attaining this epigraph minimum. At these at most $n$ scenarios,
\[
   w_{i a_i j}+D_{i a_i j}z_i+h_j\le h_i+\lambda
            \quad(i\in I,\ j\in J_{i a_i}).                            \tag{5}
\]
For any competing vector $u$, choose $i$ maximizing $u_i-h_i$ on $I$. All successors lie in $I$, so (5) gives the same upper bound with $u$ in place of $h$ at that $i$. This proves $\lambda_*=\lambda$, proves attainment, and shows that retaining only the scenarios $\{z_i:i\in I\}$ leaves the optimal margin unchanged. The scenarios need not coincide. This argument also explains why taking a separate best vector in each scenario can give a different answer.

The lower and upper certificates are short and need no game solver to check. On the lower side verify feasibility of the replies in (3) and the inequalities for $x$. On the upper side check that $I$ is nonempty, successors stay in $I$, each selected $z_i$ belongs to $Z$ and all terms satisfy (5).

There is a shorter prior route to the **existence** of the upper obstruction. Write $F_i=\min_a F_{ia}$. Apply the dual Collatz–Wielandt statement of [Akian, Gaubert and Guterman, Lemma 2.8 and Remark 2.10](https://arxiv.org/pdf/0912.2462v3#page=10) to $F$, equivalently to the map $x\mapsto-F(-x)$ with signs reversed. The operator is monotone and commutes with adding constants. It is finite on finite vectors and continuous on the extension allowing positive infinity. Indeed, the offsets are bounded uniformly by compactness, so a row with a successor tending to positive infinity tends there uniformly, and each remaining row is continuous by the sup norm bound on the finite coordinates. The dual eigenvector at the common margin has at least one finite coordinate. On its finite coordinates choose minimizing rows and attaining scenarios. All successors of those rows must be finite, giving precisely the upper certificate (5). Compare also [Akian, Gaubert, Qi and Saadi, Proposition 24](https://arxiv.org/pdf/2106.01930#page=19) for witnesses in tropical regression. We make no priority claim for that existence principle. Our focus is the simultaneous construction with implicit replies, its complexity and the sharp example below.

## 4. Computing the Blackwell choices with implicit replies

The discrete input counts the combinatorial dimensions and the bits of rational $C,D$. Offsets $w,b$ are scalar inputs. In this section “short” means bit length polynomial in the discrete input. We use the same computational model as the LP theorem. We explain the algorithm because expanding all vertices of (3) could take exponential time.

**Preserve signs.** For fixed selected vertices and minimizing rows put $K(t)=I-(1-t)P$. Its determinant is positive on $0<t\le1$ by nonsingularity and its value at one. For any vertex of any row consider
\[
 N_{ia,q}(t)=\det K(t)\,r_{ia}(q)
        +\big((1-t)p^\top-e_i^\top\big)\operatorname{adj}(K(t))r.      \tag{6}
\]
The tests are $N\ge0$ on the chosen replies and $N\le0$ on all replies to the chosen minimizing rows. These tests suffice to fix the Bellman vector. To preserve maximization on unchosen rows as well, include differences of two such polynomials for a fixed row. Their coefficients are linear forms in the vector of offsets $w,b$ with short rational coefficients. Indeed the chosen transition coordinates and the dual multipliers have short descriptions. Only one reward column occurs per determinant, and the degree is at most $n$. These bounds do not involve a count of the vertices.

Here is one explicit way to budget the comparisons. Take $L\ge2$ larger than all dimensions of a single system, the offset count, $n$, and all numerator and denominator bit bounds for entries of the capped vertices. Such a polynomial $L$ follows from the displayed cap and a second determinant bound on the capped systems. For each comparison there are at most $(n+2)L$ rational entries of chosen and competing replies. Their denominator product is at most $2^{(n+2)L^2}$. Its power $n+2$ clears each product. A product contains at most $n+2$ vertex factors. Expanding the affine entries of $K$ in $t$ and the reward dot products gives at most $8(n+1)! 4^{n+1}L^3$ signed terms per coefficient, with factors of magnitude at most $2^L$. Thus the cleared integer forms have coefficient one-norm below $2^{100(L+1)^5}$. Enlarging the polynomial further has no effect on the argument.

By [OpenAI, Lemma 5.4](https://mathcommunity.github.io/oai-math-revised/papers/Strongly-polynomial-linear-programming-November-24-2026/paper.pdf#page=20) replace the offsets by short integers preserving the signs of **all** these forms, including zeros. No enumeration is needed. Keep the same capped reply polytopes for the short problem. The rounded $b$ need not describe a nonempty uncertainty set. It is only a payoff coefficient in (4) and never used to define a new primal uncertainty set.

For the short coefficients choose a common power $t_0=2^{-d}$ with $d$ short in **value**. For instance, take $d=100(L+1)^5+H+4$ if every rounded offset has absolute value at most $2^H$. After the common clearing, the leading nonzero coefficient at zero has magnitude at least one and every coefficient has magnitude at most $2^{d-4}$. The tail after factoring out the lowest power has absolute value at most $2^{d-4}t_0/(1-t_0)<1$. All signs at $t_0$ match those at $0+$ for the original data.

**Solve the short fixed point.** Take a positive power of two $B$ bounding every absolute short reward divided by $t_0$, with $B\ge1$. The cap gives such a power with polynomial exponent. Divide the Bellman map's reward terms by $B$. It now maps the unit sup norm cube into itself and contracts with modulus at most $1-t_0$. Evaluate at dyadic vectors by solving the explicit rational LPs in (3) with the scaled rewards and taking row minima. Round the result in the cube to the requested dyadic precision. All data in each evaluation have polynomial bit length in the discrete size and requested precision.

For the fixed point a minimizing row and vertex reply exist in each coordinate. The resulting square system with short coefficients gives a computable polynomial bound $H'$ on the numerator and denominator bit lengths of the scaled solution by Cramer's rule. One can use the worst-case bit bound on the vertex coordinates, scale, short rewards and discount to clear all entries in this single system, then bound each determinant by $n!$ times the largest cleared magnitude to power $n$. Use [OpenAI, Theorem 8](https://mathcommunity.github.io/oai-math-revised/papers/Strongly-polynomial-linear-programming-November-24-2026/paper.pdf#page=38) at accuracy $2^{-2H'-4}$ and recover the unique rational in each error interval of denominator at most $2^{H'}$ by continued fractions. Distinct such rationals are separated by at least $2^{-2H'}$. This is the exact-recovery idea also used in [Suilen and Pérez, Lemma 11](https://arxiv.org/pdf/2612.22698v1#page=11) and [Theorem 16](https://arxiv.org/pdf/2612.22698v1#page=14) for rectangular robust discounted MDPs. Optimize each row at the recovered point, fixing a vertex by successive coordinate extrema on its optimal face, then select a minimizing row in every coordinate.

**Return to the original input.** The tests (6) transfer those discrete choices to (4) for all small positive $t$. To compute $g,h$, expand the determinant and adjugate times the original reward column by interpolation from small integers. For a coordinate write the denominator as $t^k(d_0+d_1t+\cdots)$ with $d_0\ne0$. For $k\ge1$ let $a_{k-1},a_k$ be the corresponding numerator coefficients, padding by zeros. The simple-pole bound forces lower coefficients to vanish. Then
\[
   g_i=a_{k-1}/d_0,\qquad h_i=(a_k-d_1 g_i)/d_0 .
\]
For $k=0$ use $g_i=0$ and $h_i=a_0/d_0$. Interpolation is ordinary polynomial algebra and does not require the matrix at a sample to be invertible. Form the potential and solve the original epigraph LPs for (5), using [OpenAI, Theorem 1](https://mathcommunity.github.io/oai-math-revised/papers/Strongly-polynomial-linear-programming-November-24-2026/paper.pdf#page=1) on the original scalar data.

All bit algorithms in the middle run only on short discrete data. The compression, interpolation and final LP solves have polynomial intermediate bit lengths on rational input. For the interpolation this also follows directly by determinant expansion after clearing denominators and the bit bounds for inverse Vandermonde matrices on the small grid. The arithmetic uses a bounded number of successive linear algebra layers. In particular when the slopes and the matrix describing uncertainty have polynomially bounded encoding length in the dimensions, the algorithm is strongly polynomial in the dimensions **even with unrestricted scalar offsets and uncertainty right-hand sides**. On unrestricted rational input it is polynomial in the full binary length.

## 5. Sharpness with shared uncertainty

Take $n\ge2$, a single cycle $i\to i+1$ with indices modulo $n$, and the common simplex $Z=\Delta_n$. The only term in row $i$ has weight
\[
                        w_i(z)=1-(1+1/n)z_i .
\]
For a nonempty finite scenario set $S$, the best margin is the average of the rowwise minima. Summing the cyclic inequalities proves the upper bound, and setting each inequality to equality with the minimized weights gives a consistent potential by telescoping. Thus the margin equals
\[
       1-\frac{1+1/n}{n}\sum_i\max_{z\in S}z_i .
\]
The sum of maxima is at most $|S|$, since each scenario has total mass one and all entries are nonnegative. Every set of at most $n-1$ scenarios therefore permits margin at least $1/n^2$. The full simplex, or the $n$ unit vectors, has margin $-1/n$. No smaller collection can even certify infeasibility at margin zero. In particular the scenario-by-scenario problem has a positive margin in this example. Scaling all weights shows its additive gap from the common-vector problem is unbounded.

## 6. How much power is hidden in a single interval?

There is a precise equivalence for the **existence of strongly polynomial algorithms** with rational numbers supplied as numerator and positive denominator scalars.

* Decide existence of a common finite vector at margin zero with one interval parameter and arbitrary affine slopes.
* Compute exact values and optimal policies in ordinary finite turn-based stochastic games with arbitrary rational transition probabilities, rewards and a common rational discount supplied as input.

The number of operations in this equivalence is polynomial in structural dimensions alone. Bit sizes are polynomial in input length. The equivalence is about arbitrary probabilities in **two-player** games. Section 1 already settles the deterministic question.

### From the game to one interval

Write the unnormalized discounted Bellman equations as
\[
 v_i=\min_a\max_b\{r_{iab}+\gamma P_{iab}v\}.
\]
One player has a single choice at each state. If the discount is zero, compare immediate rewards directly. Now take $0<\gamma<1$. Use a free reference coordinate $x_o$, put $H=1+\max |r_{iab}|/(1-\gamma)$, and constrain every other coordinate $x$ to $|x-x_o|\le H$ by two deterministic rows. Give every uncertain row the same parameter $s\in[-2H,2H]$.

For two coordinates $u,v$ and $0\le p\le1$ the row
\[
             y\le\max\{u+p s,\ v-(1-p)s\}\quad\text{for all }s           \tag{7}
\]
says exactly $y\le (1-p)u+pv$. Indeed the convex combination of the terms has that constant value, and $s=v-u$ is allowed and equalizes them. Equal successor coordinates can instead use a single deterministic row.

For each action implement the distribution giving mass $\gamma P_{iab,j}$ to $x_j$ and $1-\gamma$ to $x_o$ by a binary tree of conditional probabilities. Omit zero subtrees. Use (7) at each internal node. A node value is bounded above by its expected leaf coordinate, and all bounds can hold at equality by backward evaluation. For each $i,a$ impose $x_i\le\max_b(r_{iab}+y_{iab})$ with $y_{iab}$ the corresponding root. Duplicate terms referring to the same coordinate can be merged when their slopes agree, or represented by separate copies forced equal by deterministic rows.

With $d_i=x_i-x_o$, every feasible vector gives $d\le T(d)$, so monotonicity and contraction imply $d\le v$. Conversely $d=v$ with all tree evaluations exact is feasible by the discount bound and convexity. A deterministic row $x_o\le x_s-\tau$ therefore tests $v_s\ge\tau$.

No binary search on rewards is needed to recover exact policies. To compare two action values at the same state, create separate forced starts playing those actions and then continuing in the original game. Make a disjoint copy of the second problem with rewards negated and owners exchanged. A fresh zero-reward chance start takes the first forced start or the negated second with equal probabilities. Its value is $\gamma/2$ times the difference of the two action values. Apply the threshold-zero test and use pairwise comparisons to choose optimizing actions at every state. Solving the resulting policy equations gives the exact values. Determinants give polynomial bit lengths. The construction uses a polynomial number of rational operations, including the tree sums and ratios.

### From one interval to the game

With $s\in[l,u]$, for each row the dual response to input $x$ is
\[
 \max_{p\in\Delta(J)}
   \left\{p^\top(w+x)+\min(l\,p^\top D,\ u\,p^\top D)\right\}.
\]
On each side of $p^\top D=0$ this objective is linear. The vertices of a simplex cut by one half-space are surviving unit vectors and crossings of edges with the cutting plane. Indeed a point with three positive coordinates has a nonzero two-sided feasible perturbation preserving their sum and the slope, and an off-plane point with two positive coordinates can move along its edge. Thus only quadratically many replies are needed, obtained by rational operations.

We can solve (4) with these explicit replies at one suitably chosen rational $t_0$, with **no offset rounding**. To see how to choose it without examining any input bits, form a scalar
\[
        B=2+\sum_{\text{entries }a/b}(|a|+b)
\]
over the explicit reply probabilities and rewards, keeping their unreduced integer pairs. In (6) and the row differences there are at most $(n+2)(n+1)$ such scalars per comparison. Clear their denominators by a common product raised to $n+2$. The expansion has at most $8(n+1)!4^{n+1}(n+2)^3$ terms and at most $n+2$ factors per term. Consequently all integer coefficients have magnitude at most $B^{100(n+2)^5}$. Taking
\[
  \eta=B^{-100(n+2)^5-4},\qquad t_0=1-(1-\eta)^2
\]
makes the sign determined by the lowest nonzero coefficient throughout $0<t\le t_0$, by the same geometric tail bound as in §4. Exponents have polynomial numerical value. No logarithm, rounding or readout of bit lengths is necessary.

A common-discount game with discount $1-\eta$ simulates (4). Min goes from $i$ to $(i,a)$ at zero reward. Max chooses a reply, pays its reward to Max divided by $1-\eta$, and passes to a successor under $p$. The two discounts multiply to $1-t_0$. The hypothesized game algorithm gives optimal choices, hence (6) transfers them to $0+$. Sections 2 and 3 give the answer by comparing the recovered minimum gain to zero. All powers, sums, ratios and polynomial interpolations have polynomial bit sizes. This proves the converse.

## 7. Scope of verification

The computational ingredients in the affirmative answer are external theorems. The additional results separate a directly checkable tropical certificate from the algorithm producing it. The formal proofs concern the deterministic potential criterion, the stochastic gain and bias inequalities and their finite obstruction, the scenario bound and the interval representation of stochastic choices. The polynomial LP, fixed point search, coefficient budgets and algorithmic reductions in full are manuscript arguments. No strongly polynomial bound independent of arbitrary probability bit lengths for general stochastic games is assumed except in the explicitly conditional direction of the equivalence.
