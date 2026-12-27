# Exact robust planning with an input discount and full-simplex uncertainty

**Claim.** Both balls in the question admit deterministic strongly polynomial algorithms, even with a binary-encoded discount. Each row can choose its own norm and radius. The balls are cut out in the **whole** probability simplex, as in the displayed definitions of FRL-711. In particular an entry with nominal mass zero can acquire positive mass. The result does not cover arbitrary row-dependent restrictions on the set of possible successors. This distinction matters for reductions from stochastic games.

Our output includes exact values, a deterministic optimal action in every state and a worst transition row for every state and action. We use the arithmetic and bit conventions of [OpenAI, Strongly polynomial linear programming, Theorem 1 and §3.4](https://mathcommunity.github.io/oai-math-revised/papers/Strongly-polynomial-linear-programming-November-24-2026/paper.pdf#page=13), hereafter **LP**. Scalar operations are field operations and comparisons. We count operations on explicit strings by bit time. The number of steps is polynomial in the numbers of states and actions, independently of the numerical inputs, and intermediate bit lengths on rational data are polynomial in the input length. This is an existence bound for a new algorithm. No iteration bound for unmodified robust policy iteration is asserted.

There are two main ideas.

1. Guess a least-valued state. Every ambiguous row can now send a definite amount there. The amount can be tiny, but controls all the uncertainty left in that row within a factor of the state count. Fix the value paid on this part and solve ordinary planning problems for the other fixed transitions. This gives a contraction whose rate is uniform in the discount. Repeatedly certify one new comparison of state values.
2. The payment is one unknown scalar. We show how to do exact parametric search through the ordinary planning problems. Merely citing a strongly polynomial LP algorithm would leave a gap here. Its internal comparisons need not be affine in the payment. We use the **online compression** and **price search** results of LP separately. We can simulate a test at an exponentially remote logarithmic scale without ever constructing a scalar of that size.

## 1. Scope and previous answers

[Asadi et al., Corollary 18 and §6](https://arxiv.org/pdf/2601.23229v1#page=13) give the fixed-discount box result, for a model with designated successor sets. Their conclusion also asks about variants of policy iteration. We address the algorithmic alternatives in the catalogue. [Asadi, Chatterjee, Montaseri and Shafiee, Theorems 1–2](https://arxiv.org/pdf/2605.07459) already give the fixed-discount result for total variation. [Zhong and Ye](https://arxiv.org/pdf/2610.02131) develop further fixed-discount algorithms and LP representations. [Suilen and Pérez, Theorem 16](https://arxiv.org/pdf/2612.22698v1) give exact polynomial **bit** complexity with a binary discount for substantially more general polyhedra. Their recovery precision can depend on input bit lengths. The contribution sought here is a dimension-only arithmetic bound at variable discount for the two full-simplex families.

Write $n\ge1$ for the number of states, $0<\gamma<1$, and work row by row with nominal distribution $p$, reward $r$ and radius $\kappa\ge0$. All action sets are finite and nonempty. A row index includes the action. Vectors are columns unless used as probability rows. All logarithms below have base two.

## 2. A common destination for part of every row

For each candidate state $b$, construct smaller uncertainty sets consisting of rows

$$
l+\beta e_b+z,\qquad
0\le z\le h,\qquad \sum_i z_i=B=R-\beta,\qquad R=1-\sum_i l_i .
$$

The vectors $l,h$ and the masses $\beta,B$ may vary by row. We require $0\le\beta\le R\le n\beta$, enough capacity for $B$, and equality of the original and smaller row minima whenever $x_b=\min_i x_i$. Here and below $R=0$ is allowed.

**Total variation.** Put $\beta=\min(1,\kappa/2)$ for an $\ell_1$ radius, or cap the TV radius itself at one. Take $l_i=(p_i-\beta)_+$ and $h_i=p_i-l_i$. Then $R=\sum_i\min(p_i,\beta)$ is between $\beta$ and $n\beta$. The new row removes exactly $\beta$ from $p$, with coordinate removals $h-z$, and adds it at $b$. This is feasible even if the removal and addition overlap. Conversely, an original row removes and adds equal masses $a\le\beta$ by the positive and negative parts of its difference from $p$. Move all additions to $b$. Remove a further $\beta-a$ from the remaining nominal mass $1-a$ and add it at $b$ too. Neither step increases the cost at a least coordinate. The combined removals automatically respect $h$ since each is at most both $p_i$ and $\beta$.

**Box.** Set $l_i=(p_i-\kappa)_+$, $R=\sum_i\min(p_i,\kappa)$, $\beta=\min(\kappa,R)$ and $h_i=p_i+\kappa-l_i-\beta\,1_{i=b}$. The upper endpoint need not be capped at one because all rows are probabilities. Every original residual capacity is at least $\kappa$ and $R\le n\beta$. If a minimizing row has residual mass less than $\beta$ at $b$, move enough residual from the other sites to reach $\beta$ there. This preserves feasibility and does not increase the cost. Splitting off that mass gives the asserted row.

Both constructions use the ability to add to $b$. In both, minimizing $zx$ over the residual set is just filling capacities in increasing order of $x_i$ until the mass is exhausted. Indeed, every initial segment of that fill has the greatest feasible mass on that segment. Summation by parts proves optimality, including ties.

Let $T^b$ be the usual discounted max-min operator with these smaller sets. Its fixed point $v^b$ exists and is unique by sup-norm contraction. For **any** minimizer $b$ of the original fixed point $v$, the row identities give $T^b v=v$, so $v^b=v$. Conversely $v_b^b=\min_i v_i^b$ is enough to certify the original solution. We can try all $b$. Any maximizing action at the certified fixed point and the corresponding minimizing rows are optimal by the Bellman inequalities, iterated with bounded discounted tail. In fact the rows give an upper bound against every agent and the actions give a lower bound against every nature strategy.

## 3. Solve with a specified payment

Replace $x_b$ in the term $\beta x_b$ alone by a scalar $t$. Denote the fixed point by $u(t)$. Thus

$$
u_i(t)=\max_a \{r+\gamma(lu(t)+\beta t+\min_z zu(t))\}.
$$

The scalar test is the sign of $u_b(t)-t$. For two payments at distance $d$ put $E=\|u(t)-u(t')\|_\infty$. The row inequalities give $E\le\gamma\max(E,d)$, hence $E\le\gamma d$. The test function is strictly decreasing with unique zero $\lambda=v_b^b$ since $u(\lambda)=v^b$. This holds for every guessed $b$, including an incorrect guess.

### 3.1. A faster contraction

For fixed $t$ abbreviate $u=u(t)$. Given $x$, define $F(x)=y$ by solving the ordinary planning problem

$$
y_i=\max_a \{r+\gamma(ly+\beta t+\min_z zx)\}.
$$

The term $ly$ remains inside the solve. All terms involving $x$ are computed before it. Such a solve, also with any fixed nonnegative substochastic rows in place of $l$, takes strongly polynomial time by LP. Minimize the sum of coordinates subject to all Bellman lower bounds. The fixed point is feasible and below every feasible vector by monotonicity and contraction, hence uniquely optimal.

We have $F(u)=u$. Put $D=\|x-x'\|_\infty$ and $E=\|F(x)-F(x')\|_\infty$. At a state of largest absolute difference, using a maximizing action on the larger side gives for some row

$$
(1-\gamma+\gamma R)E\le\gamma B D.
$$

Since $B\le(1-1/n)R$, the Lipschitz constant is at most $1-1/n$, including rows with $R=0$. The amount of probability sent to $b$ does not need a uniform positive lower bound.

### 3.2. Turn the rate into an exact algorithm

Maintain a strict partial order of proved strict comparisons of $u$, initially empty. Put

$$
D_*=\max\bigl(\{0\}\cup\{|u_i-u_j|:i,j\text{ incomparable}\}\bigr).
$$

This is only an analysis quantity. Extend the order linearly in any deterministic way. In each row freeze the fill $z^0$ from that extension, solve the ordinary problem with transition $l+z^0$ and reward $r+\gamma\beta t$, and call the result $w$.

The frozen fill costs at most $B D_*$ more at $u$ than an optimal fill $z^*$ taken in true order. Indeed, match excess mass $z^0_i-z^*_i>0$ to deficits $z^*_j-z^0_j>0$. Each such $i$ precedes $j$ in the extension since $i$ is used there and $j$ has unused capacity. Each $j$ precedes $i$ in true order for the reverse reason. They are incomparable, and the total matched mass is at most $B$. Thus with $E=\|w-u\|_\infty$, comparison of the fixed points at a state of maximum error gives for some row

$$
(1-\gamma+\gamma\beta)E\le\gamma B D_*,
\qquad E\le (n-1)D_* .
$$

The bound holds also when $\beta=0$, since then $B=0$. It does not require the estimated values to obey the partial order.

Starting at $w$, apply $F$ exactly $4n^2$ times, obtaining $x$. Then $\|x-u\|_\infty\le D_*/8$. Indeed $(1-1/n)^n\le1/2$ by the binomial inequality (and directly for $n=1$), and $2^{4n}\ge8n$. Pick a pair giving the largest absolute estimated gap among incomparable pairs. If $D_*>0$, that estimated gap is at least $3D_*/4$ and the error of **any** gap is at most $D_*/4$. Its strict sign is therefore correct. Record it, take transitive closure and repeat. If there is no positive estimated gap, $D_*=0$ and $x=u$ exactly, so return $x$.

There are at most $\binom n2+1$ phases, each with $1+4n^2$ ordinary solves. All greedy steps, comparisons and linear extensions use polynomial work. This proves the scalar test algorithm without knowing $\lambda$. Its form will also let us execute it **at** $\lambda$.

## 4. What the scalar search must simulate

For fixed guessed $b$, follow the program in §3 along any one branch. Each ordinary planning problem has rows independent of $t$ and rewards affine in $t$. Given the set of tight actions we choose a deterministic one per state and solve its linear equations. The inverse exists by contraction. Consequently the entries returned are affine in $t$ with the branch fixed. This remains true through successive calls to $F$ because only the chosen fills, the new base rows and the preceding affine values enter the next problem. Comparisons of gaps use their signs and then differences of oriented gaps. All external predicates are signs of affine forms.

Two facts will allow access to the internal LP decisions.

* For each ordinary solve we only need signs and approximate substitutes for logarithms of certain minors. We derive the needed interface from LP below.
* For these particular solves, every such minor is zero or a product and quotient of a bounded number of constants and **affine** factors of $t$. In particular we never need to compare $t$ to an algebraic root of higher degree.

### 4.1. The matrix and its minors

Write the ordinary planning LP as maximizing $c^\top x$ subject to $Ax\le d(t)$, where the objective is minus the sum. Split the free variables as $x=x^+-x^-$. Let $C$ be the nullspace of the matrix $M(t)$ of the following homogeneous equations, with columns $X=(x^+,x^-,s)$, $Y=y$, and a final scalar $q$.

$$
Ax+s-d(t)q=0,\qquad A^\top y-cq=0,\qquad c^\top x-d(t)^\top y=0.
$$

Nonnegative vectors with $q=1$ represent optimal primal-dual pairs. Such vectors exist by the ordinary solve and LP duality. A slack coordinate is positive on some nonnegative vector of $C$ exactly when that inequality is slack at the unique optimum. For the forward direction add the witness to a solution with $q=1$ and renormalize. The reverse direction uses any optimal pair. Thus the coordinate decisions of [LP §3.2](https://mathcommunity.github.io/oai-math-revised/papers/Strongly-polynomial-linear-programming-November-24-2026/paper.pdf#page=11) suffice, without a numerical value for $t$.

Each square minor of $M(t)$ is affine or a signed product of two affine factors. The only variable entries are in column $q$ in the primal rows and the last row in columns $Y$. A degree-two term would use both. If the minor has $j$ primal rows and $k$ dual rows, such a term requires $j-1$ columns from $X$ and $k+1$ from $Y$, as well as $q$ and the final row. In this case **every** determinant term must assign $q$ and all $X$ columns to the primal rows. The determinant therefore factors, up to the permutation sign, into the primal block and the block of the remaining rows on $Y$. Otherwise the whole determinant is affine. The coefficients are found by evaluating the relevant determinants at zero and one, including tests for identically zero factors.

Use bordered minors to select independent rows $U$ of $M$ and a nonsingular pivot block $P$ of those rows, after column permutation $U=[P\ Q]$. A row basis of $C^\perp$ is $U$, and a row basis of $C$ is $[-(P^{-1}Q)^\top\ I]$. A minor of the latter, after expansion on identity columns, is zero or up to sign a minor of $P^{-1}Q$. By replacing the corresponding columns of $P$ by columns of $Q$ its value is a minor of $U$ divided by $\det P$, with the appropriate sign. A square minor of the block basis of $C\times C^\perp$ is zero or the signed product of one minor from each side. The empty determinant is one. We need at most six affine factors per nonzero minor and can get all signs by affine tests, including the rank decisions at exceptional payments.

### 4.2. A finite family known by descriptions

Call the scalar data of the problem the base inputs. All constant affine coefficients just described are ratios of integer polynomials in those inputs. We include all branches, even ones which need not be taken. The family also includes the possible values of $\lambda$. Indeed choose an action per state and a minimizing fill at $v^b$ and solve the linear system with full rows $l+\beta e_b+z$. The resulting coordinate is one such ratio. We do not know its index.

Here are uniform size details, important for using the compression theorem. Fix every fill permutation, truncation branch, selected action, pivot index and row or column list relevant to one expression. A basic fill and a transition entry are affine in the nominal coordinates and radii with small rational coefficients, using a single partial fill rather than a chain of subtractions. An ordinary solve has entries of $I-\gamma P$ of bounded degree after clearing twos. Represent both coefficient vectors of the preceding affine values with **one common denominator**. A new right hand side uses a linear combination of those vectors and a fresh affine reward. Clear that same denominator and the small fixed denominators, then multiply by the adjugate and append the determinant to the denominator. A new phase can start from scratch. Each update thus adds at most a polynomial in the dimensions to the degree and the logarithm of the polynomial coefficient 1-norm. This follows by submultiplicativity, the factorial bound on the number of determinant terms, and addition of at most polynomially many products. No old denominator is raised to the size of the new system at each step.

At the end one more level of polynomial-size determinants, affine roots, and differences of two such roots or of a candidate payment and a root preserves polynomial bounds. We allow the numerator and denominator polynomials of these ratios separately. Evaluation of each is strongly polynomial with polynomial intermediate bit lengths. For example clear small constants in the input polynomials, use the division-free scaled determinant routine of LP §3.4 and propagate the right hand sides with the same common scales. With rational scalar inputs one may bound reduced heights by putting all base inputs over their common denominator to the power of the degree. With numerator-denominator inputs one can explicitly homogenize to that degree, carrying integer scales for clearing twos and the factorials of scaled determinants. Products of successive fresh scales have polynomial bit length. These representations also evaluate singular determinant candidates without dividing by zero. Only choose nonzero denominators for ratios.

There is a computable polynomial bound $J\ge 2$ on the bits describing any **one** possible root of a nonconstant affine factor or external test, increasing it so there are at most $2^J$ such descriptions. In particular the bound does not count transcripts of a numerical LP solver. Only the chosen actions, permutations and other discrete structural data above matter. They have polynomial length by §3. The same kind of bound applies to the other indices. Invalid descriptions need never be requested. All polynomial bounds below can be fixed in advance from the dimensions by composing these estimates.

## 5. A tolerant interface to the LP algorithm

We give details to specify exactly how little access to an unknown payment suffices. We invoke the published price theorem, projection lemma and online compression theorem of LP. The changes to their use here concern access to matrix minors, including minors on which no query is made.

Write $f\sim_M g$ if every integer affine form of coefficient 1-norm at most $M$ (including the constant) has the same sign, including equality, on the two vectors. [LP Lemma 4.1](https://mathcommunity.github.io/oai-math-revised/papers/Strongly-polynomial-linear-programming-November-24-2026/paper.pdf#page=15) says that feasibility of a finite linear system, allowing strict inequalities, in $k$ unknowns and parameters $f$, with integral row norms at most $A\ge2$, transfers to $g$ if $M\ge(k+1)A^{k+1}$. The bound is independent of the number of constraints.

**Minor interface.** For a space $C$ on $N$ coordinates let $B_0$ be the ordered row basis of $C\times C^\perp$ above. Use a uniform upper bound $N_0\ge N$ for the problems under consideration. Put

$$
P=10000N_0^2,\quad E=P+8,\quad e=2^{-E},\quad A=(E+10)2^E,
\qquad 2^K\ge (N_0+1)A^{N_0+1}
$$

with the least such integer $K$. Suppose the signs and zeros of requested minors are exact, and for each requested nonzero minor one gets a short rational $\widehat f_u$. It suffices that all answers in this solve extend to assignments on **all** nonzero minors with

$$
\|\widehat f-f\|_\infty\le e/8,\qquad f\sim_{2^K} g,\qquad
\|g-\ell\|_\infty\le e/8,\qquad |\widehat f_u|\le H_0 ,
$$

where $\ell$ denotes the actual log absolute minors and $H_0\ge 1$ is a known integer with polynomial bit length. Neither $f$ nor $g$ is requested. Then the coordinate decisions of §4.1 use polynomially many requests and polynomial bit work in the dimensions, answer lengths and $\log(H_0+1)$.

**Justification.** We spell out the tolerance change to [LP §§4.1–4.4](https://mathcommunity.github.io/oai-math-revised/papers/Strongly-polynomial-linear-programming-November-24-2026/paper.pdf#page=14). Cofactor rows are formed from prefixes of $B_0$ and a list of one fewer pivot columns. Their nonzero entries are signed minors. These rows include a representative for each circuit, a minimal-support direction. For each such cofactor list, at prices $p$ take a maximizing slot $t_0$ for $\rho_s(\widehat f,p)=\widehat f_{u(s)}-h_s p_{i(s)}$, with $h_s=\pm1$ the side of slot $s$. Put $w=\rho_s-\rho_{t_0}\le0$. For the analogous difference $\Delta$ using parameters $f$ and unknown lifted prices, impose

$$
e\lfloor w/e\rfloor-e\le\Delta\le e\lceil w/e\rceil+e
\quad(w\ge -E),\qquad
\Delta\le -E+e\quad(w<-E).
$$

The original prices satisfy these constraints since the difference error is at most $e/4$. After multiplication by $2^E$ the norm bound is $A$, even when prices themselves are large. Hence one lift works with parameters $g$ for all lists simultaneously. At the true logs the differences are within $3e$ of $w$ above the cutoff and at most $-E+2e$ below it. Thus relative to the chosen pivot the true magnitudes after reciprocal scaling differ from $2^w$ by at most $8e$.

Run the elimination of LP §4.4 using those same estimated maxima, exact signs and rational approximations to $2^w$ within $e$ (zero below the cutoff). This uses bounded-interval exponentiation in bit arithmetic only. Each new pivot extends a nonsingular minor. As in that section the corresponding true scaled rows have pivot magnitude one, zeros at earlier pivots and entries at most two in magnitude. Orient the rows to give positive diagonal in the triangular change of basis. Successive subtraction bounds the coefficients for representing a unit vector by $3^{j-1}$ at row $j$. The approximate rows are within $9e\le2^{-P}$ of the true ones.

Assign a circuit the integer demands $1+H_0+\lfloor\widehat f_{u(s)}\rfloor$ using one fixed representative, so all lie in $[1,4H_0]$. A surplus maximizer has $w>-1$, giving true scaled magnitude at least $2^{-1-6e}\ge1/3$ times the largest. This is exactly the calibration guarantee of LP Theorem 3 with the stated precision and demand bound. In particular the unseen circuits have common demands for all price queries. [LP Theorem 2 and §3.2](https://mathcommunity.github.io/oai-math-revised/papers/Strongly-polynomial-linear-programming-November-24-2026/paper.pdf#page=11) now apply unchanged. The label tests are ordinary rational feasibility on short data. This proves the interface. Answers at repeated minor indices can be cached.

## 6. Compression before knowing the payment

Apply [LP Theorem 4 and Remark 5.5](https://mathcommunity.github.io/oai-math-revised/papers/Strongly-polynomial-linear-programming-November-24-2026/paper.pdf#page=16) to **constant** polynomial values from §4.2. More precisely, for each scalar ratio needed below, include its nonzero numerator and denominator polynomials. These ratios include constant factors, slopes, differences between any two affine roots and differences between any candidate payment and any such root. Use a large enough polynomial dimension parameter $d$ that there are at most $d^2$ base variables, degrees at most $d$ and coefficient 1-norms at most $d!$. Section 4.2 ensures this and strongly polynomial evaluation of a requested index. We use the family extension of the theorem, not a matrix with explicitly enumerated columns.

For clarity take

$$
D=E+30,\quad \eta=2^{-D},\quad L=K+4D+4J+100,\quad Q=2L+5 .
$$

At precision $Q$ this single procedure returns explicit short rational substitutes for log absolute values on demand, or signals a restart. Since the last restart all answers extend simultaneously to vectors $f^0,g^0$ on the whole family with

$$
f^0\sim_{2^Q}g^0,\qquad
\|g^0-\ell^0\|_\infty\le 2^{-Q},\qquad
\|f^0\|_\infty\le F_0 ,
$$

where $\ell^0$ consists of the true logs and the integer $F_0\ge1$ has a known polynomial bit bound and is available at initialization. A restart discards **all** work of the search since the preceding restart but retains the compression engine. The number of restarts and the cost per request are polynomial. In a run fix any simultaneous extension justifying the answers. None of our tests depends on knowing the unrequested entries.

Write $F(c),G(c)$ for numerator minus denominator coordinates of these vectors in a chosen representation of a nonzero ratio $c$. Thus $G(c)$ is within $2^{1-Q}$ of $\log|c|$. Consistently use the same index for any chosen expression. Fix once and for all an existing representation of the actual $\lambda$ from §4.2, for the proof only. For an affine root $a\ne\lambda$ we want to approximate

$$
X_a=F(\lambda-a).
$$

We cannot request this directly, because the representation of $\lambda$ is unknown. Sections 7–8 provide an oracle which, at any short rational $z\in[-2F_0,2F_0]$, tells which side of $z$ contains $X_a$ **whenever** $|X_a-z|>16\eta$. Either answer is allowed in the band. The guarantee holds for every common extension and the fixed representation of $\lambda$.

Here is how this suffices. In the computation at $\lambda$ test signs of affine factors exactly by running the ordinary fixed-payment algorithm at their roots. Constant signs are immediate. For a nonzero factor $c(\lambda-a)$, binary search in $[-2F_0,2F_0]$ for $X_a$, enlarging the retained half at the midpoint by $16\eta$ and intersecting with the old interval. The width after $k$ tests is at most $4F_0\,2^{-k}+32\eta$. Polynomially many tests give an estimate within $64\eta$. Use $F(c)$ plus this estimate for its log substitute, and just $F(c)$ for constant factors. Add and subtract for products and quotients.

For the interface of §5 take $f$ to be these expressions with exact $X_a$ and $g$ with the corresponding $G$ entries. Even for unseen minors the required estimates exist, taking $\widehat f=f$ where no value was returned. There are at most six affine factors with at most two ratios apiece. This gives $\|\widehat f-f\|_\infty\le384\eta<e/8$ and $\|g-\ell\|_\infty\le24\cdot2^{-Q}<e/8$. Substitution of the expressions into an integer affine form increases its norm at most 24-fold, so the type requirement holds. Throughout, including in the auxiliary search below, use the bound

$$
H_0=1000(F_0+J+L+1).
$$

We can now simulate every ordinary solve and compare all affine outputs at $\lambda$. At termination we know the maximizing actions and worst fills there, by the same affine sign tests. Solve their **full** discounted equations as in §4.2 to recover $v^b$ exactly. This is what removes the symbolic parameter. There is no rounding of the Bellman answer.

## 7. The auxiliary test at a logarithmic threshold

Let $s=\operatorname{sign}(\lambda-a)\in\{-1,1\}$, known by the ordinary scalar test. The idea is to run §3 at a point

$$
m=a+s\,2^{z'}
$$

whose real exponent $z'$ corresponds to the compressed threshold $z$. We do not compute $z'$ or $m$. We will justify this simulation by a lift. A close encounter with any different affine root instead permits one ordinary scalar test at an explicitly constructible point. No recursive search at another unknown payment is used.

### 7.1. A simultaneous lift and a small perturbation

Augment $f^0$ by one coordinate $z$. There is a real $z_0$ such that

$$
(f^0,z)\sim_{2^L}(g^0,z_0).
$$

Indeed prescribe every sign up to this norm using linear inequalities in the one new coordinate, with the old coordinates as parameters. Equality is two weak inequalities. Apply the projection lemma since $2^Q\ge2(2^L)^2$. It is immaterial how large $z$ is, as it plays the role of a coordinate.

Choose $z'$ within $\eta$ of $z_0$ at distance at least $2^{-(D+J+2)}$ from every $\log|d-a|$ for a possible root $d\ne a$ of §4.2. The excluded intervals have combined length at most $\eta/2$ by the description count. This is just an existence argument. Whenever $|X_a-z|>16\eta$, comparison with the dyadic thresholds $\pm 16\eta$ transfers by the lifted type, so

$$
\operatorname{sign}(X_a-z)=
\operatorname{sign}\bigl(\log|\lambda-a|-z'\bigr).
$$

Thus a correct comparison of $\lambda$ to $m$ returns the required side after taking the orientation $s$ into account.

### 7.2. Rules on encountering an affine factor

All parameters of affine forms are obtained from structural descriptions, as in §4. For constants use their exact signs and $F$ substitutes. For $c(m-a)$ the sign is that of $cs$ and the substitute is $F(c)+z$.

For $c(m-d)$ with $d\ne a$, request $Y=F(d-a)$.

* If $|Y-z|>D$, the larger of $Y,z$ specifies the dominant term of $(a-d)+s\,2^{z'}$. Use its sign, times that of $c$, and the substitute $F(c)+\max(Y,z)$.
* If $|Y-z|\le D$, **stop the simulation immediately** and use the ordinary test of §8 instead, even if the encounter was only for a sign.

The first rule is exact for signs because the lifted type preserves comparison with the integer offsets $\pm D$. The true exponents are separated by more than $D-1$. The log absolute correction to the dominant term is at most $8\eta$, using $|\log(1\pm v)|\le 4v$ for $0\le v\le1/2$. These rules also cover rank tests. An identically zero form is recognized before using a root.

### 7.3. Why the simulated LP labels are valid

For a completed auxiliary run the preceding rules supplied all queried signs and substitutes. One must still justify the **unseen** minors in the calibration argument. In particular they could contain nearly cancelling terms.

For a factor $m-d$ with $d\ne a$ take the dominant coordinate in the compressed comparison between $Y$ and $z$, using either in a tie. The matched lifted entry is $G(d-a)$ or $z_0$. In the far case used in the run, leave these paired entries unchanged. In the close case, which was never queried, add to **both** entries the same dyadic number of mesh $\eta$, rounding the difference of $\log|m-d|$ from the matched lifted entry within $\eta$.

The rounded correction has absolute value at most $3D+J+10$. Indeed the lift gives $|G(d-a)-z_0|\le D$, and the true exponent gap is at least $2^{-(D+J+2)}$. Relative to the larger actual term, addition changes log magnitude by at most one, and subtraction has magnitude ratio at least $2^{-(D+J+4)}$, since $1-2^{-v}\ge\min(v,1)/4$ for $v\ge0$. The two true exponents are within $D+1$ of each other, and each is within $2\eta$ of its lifted entry. This proves the stated bound. No correction needs to be found algorithmically.

Include the slope and constant contributions, with signs in the sums for products and quotients as before. These give $f,g$ in §5, now with $\widehat f=f$ on all minors, exact agreement with every requested proxy and $\|g-\ell\|_\infty\le 6\cdot 12\eta< e/8$. To see the type agreement, substitute these expressions into a form of norm at most $2^K$ and clear the dyadic mesh by $2^D$. The resulting integer affine norm is at most

$$
2^{K+D}\bigl(25+6(3D+J+10)\bigr)\le 2^L .
$$

The same correction is present on both sides, so the lifted type applies. The bound $H_0$ covers all entries. This is why no simultaneous control of an unknown list of cancellation distances is required from the algorithm.

It follows that if the simulation completes, §5 and the exact affine signs make its scalar comparison valid at the single real point $m$ of §7.1. Explicitly, if $u_b(m)-m$ has sign $h$, return the side $sh$, with either side allowed on equality. The same reasoning applies to every completed LP in a prefix. Within an incomplete LP, price search has a polynomial bit bound for arbitrary label sequences, and the first close encounter exits. Thus the argument also controls adaptive branching up to an early exit. Any compression restart takes precedence.

## 8. The close case and the complexity bound

At a close encounter $Y=F(d-a)$, $|z-Y|\le D$. Round $z-Y$ to a dyadic $q$ of mesh $\eta$ within $\eta$. Construct a positive short rational $w$ with $|\log w-q|\le\eta$. This costs polynomial bit time since $|q|\le D+1$. For instance separate the integer power of two, approximate the exponential on the unit interval within $\eta/8$ by the usual series, and use the log bound above. The integer part is bounded **in value** by a polynomial. Now compute the ordinary scalar

$$
t_0=a+s\,|d-a|\, w
$$

and run the exact fixed-payment test there. Return $s$ times its sign with arbitrary tie resolution.

Indeed, when $X_a-z>16\eta$, we have $X_a-Y>q+14\eta$. This last comparison has short integer coefficients after clearing $2^D$, since the possibly enormous $z$ has disappeared. It transfers to $G(\lambda-a)-G(d-a)$ by the base type. Consequently $\log|\lambda-a|-\log|d-a|>\log w$. The negative case uses $X_a-Y<q-14\eta$ and the reverse strict inequality. Thus the test is correct outside the band for **any** close encounter. We use neither the validity of a hypothetical computation after that encounter nor a guess of the real exponent.

This completes the threshold oracle and the search. For clarity, the levels of execution are as follows.

1. The outer program runs §3 symbolically at $\lambda$ by the minor interface. Its direct affine sign tests call ordinary §3 at explicit roots.
2. Each required distance substitute uses a polynomial number of thresholds. One threshold runs at most one auxiliary copy of §3 with the minor interface and the rules of §7. Its requests concern constant polynomials only. In the close case it additionally runs ordinary §3 once.
3. Each ordinary call on explicit scalars uses LP Theorem 1 directly, independently of the shared compression state. The outer and auxiliary copies each have a polynomial bound by §§3–5. All sizes used in fixing the compression parameters precede the choice of $F_0$. Their bounds do not depend on its value. The polynomial bit bound on $F_0$ then controls the search length, the explicit proxy arithmetic and the price searches. The single shared compression engine has only polynomially many restarts.

One may cap every symbolic run at the combinatorial loop bounds of §3, checking consistency of the recorded strict order. For an uninterrupted prefix the common extension validates the completed calls, so such a guard cannot fail. The same prefix argument justifies descriptions on demand, without first generating the branch tree. All operations beyond §4.2 on input scalars are applications of the cited algorithms, comparisons of ratios and the construction of explicit payments by a bounded number of arithmetic layers. In an ordinary §3 run recompute the solution from the chosen policy with the common-scale rule in §4.2. Do not propagate a solver's arbitrary intermediate representation into the next right hand side. This keeps rational bit lengths polynomial throughout. No logarithm of an input number, or actual scalar $2^{z'}$, is used as an instruction.

Trying all $b$ completes the claimed strongly polynomial bound. A useful generalization is immediate. The same proof works if, for each guessed common destination, the smaller rows have the capped-fill description of §2, are structurally given with the same polynomial bounds, and satisfy $R\le k\beta$ for a known positive integer $k$ bounded by a polynomial in the dimensions. Replace $n$ by $k$ in the contraction and iteration estimates, retaining the original state count for the number of comparisons. In contrast, simply allowing a different compulsory destination in each row would introduce several hidden payments. The one-dimensional lift here gives no such algorithm.

## 9. Verification boundary

The formal results accompanying this argument address the row and comparison estimates, scalar search and certification conditions described in the scope review. The reduction to the pricing algorithm, the simultaneous constructions over unqueried minors and the polynomial resource analysis must also be checked in the manuscript. The accompanying exact finite examples and stress tests exercise the reductions. They do not implement the general strongly polynomial LP algorithm or establish an asymptotic bound by experiment.
